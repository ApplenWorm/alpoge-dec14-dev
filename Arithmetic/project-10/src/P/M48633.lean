import P.M53904

open MvPolynomial

noncomputable section
namespace w439130.w286904
open w357961.w560388.w846893

section w380513
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem w588342 (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (w317477 p (w158898 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [w317477, w158898, hj]

omit [Fact p.Prime] in
private theorem w295339 (u : v973332 (w158898 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    w548559.w265716 (w548559.w178168 K u) γ m (w317477 p (w158898 2 (m + 1)) K l) := fun j hj => by
  rw [w588342 p K m l hj]
  convert w548559.w901833 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem w464979 (u : v973332 (w158898 2 (m + 1)) → ℤ)
    (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    w548559.w790130 (w548559.w178168 K u) 0 m (w317477 p (w158898 2 (m + 1)) K l) := fun j hj => by
  rw [w588342 p K m l hj, zero_add]
  convert w548559.w901833 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem w692624 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : v973332 (w158898 2 (m + 1)) → ℤ)
    (hu : ∀ v : v973332 (w158898 2 (m + 1)),
      (w548559.v089970 B' (w317477 p (w158898 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (w548559.w178168 K u).F (u v))
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (w586601 p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  w548559.w731466.1 (w548559.w560912.v912193 _ (fun c => w548559.w789809 u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem w891253 [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : v973332 (w158898 2 (m + 1)) → ℤ) (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : v973332 (w158898 2 (m + 1))) :
    (w548559.v089970 B' (w317477 p (w158898 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (w548559.w178168 K u).F (u v) := by
  have h := w548559.w790130.v089970 (S := v129527 K (w158898 2 (m + 1))) (w548559.w957124 u) (fun c => w548559.w789809 u c) B'
    (w464979 p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem w660324 (b : v174850 (w158898 2 (m + 1))) :
    w731930 p b 0 + w731930 p b 1 = Finsupp.weight (fun v : v973332 (w158898 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem w108030 {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← w548559.w891024]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end w380513

theorem w776384 : w380513 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : v973332 (w158898 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : v973332 (w158898 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    w692624 p K m B' u (fun v => by
      have h := w548559.w265716.v089970 (fun c => w548559.w789809 u c) B' (w295339 p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have w974735 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have w127870 := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [w548559.w891024 (w := fun v : v973332 (w158898 2 (m + 1)) => p ^ v.1.2),
    w548559.w891024 (w := fun v : v973332 (w158898 2 (m + 1)) => p ^ v.1.2)] at w974735
  rw [w108030, w108030] at w127870
  refine ⟨?_, ?_⟩
  · rw [w660324, w660324]
    omega
  · have hu (v : v973332 (w158898 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := w692624 p K m B' _ (w891253 p K m B' _ hu) a b hb
    rw [w548559.w891024, w548559.w891024, Nat.cast_le] at h
    exact h

end w439130.w286904
