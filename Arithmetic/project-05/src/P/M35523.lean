module
public import P.M89084

@[expose] public section

namespace w439130.v648205.w308999

namespace w208598

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def w516077 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem w393692 {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = w516077 D φ j c := by
  simp [Matrix.mulVec, dotProduct, w516077, mul_comm]

theorem w846460 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (w516077 D φ j c) =
      w516077 D φ j (fun i => D (c i)) + w516077 D φ (j + 1) c := by
  simp only [w516077, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem w917983 {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    w516077 D φ j (fun i => a * c i) = a * w516077 D φ j c := by
  simp only [w516077, Finset.mul_sum, mul_assoc]

theorem w599172 {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    w516077 D φ j c =
      w516077 D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [w516077, Fin.sum_univ_castSucc]

theorem w426678 {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : w516077 D φ j c = 0 := by
  induction j with
  | zero => simpa [w516077] using h
  | succ j ih =>
    have := w846460 D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [w516077] using this.symm

theorem w477535 : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, w713276⟩ := w477535 n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => w713276 (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, w516077 D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [w393692 D]
          simpa [w599172, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, w516077 D φ j v = 0 := fun j hj => by
        have := congr_fun w573381 ⟨j, hj⟩
        rwa [w393692 D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        w961853 (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with w839225
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, w516077 D φ j c = 0 := fun j hj => by
        rw [w839225, w917983, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := w846460 D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [w516077] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end w208598

open w208598 in
theorem w616948 : w208598 := by
  intro K _ _ D n φ
  constructor
  · intro h w557112
    obtain ⟨c, hc, hsum, w713276⟩ := w477535 D n φ w557112
    exact w713276 (h c hc hsum)
  · intro w557112 c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero w557112 (funext fun j => ?_)
    rw [w393692 D]
    exact w426678 D φ c hc hsum j

end w439130.v648205.w308999
