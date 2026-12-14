import P.M14629
import P.M12609

noncomputable section
namespace w439130.v240138.w139103
open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : w289150 K L m)

def mono (p : ℕ × Fin c.G.natDegree) : L := c.φ ^ p.1 * c.z ^ (p.2 : ℕ)

theorem w111708 (tr : Transcendental K c.φ) (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) : LinearIndependent K (mono c) := by
  obtain ⟨hz, w795580⟩ := v221275 c monic degree root top
  have hb : LinearIndependent K (fun i : ℕ => (AdjoinSimple.gen K c.φ) ^ i) := by
    have := (Polynomial.basisMonomials K).linearIndependent.map'
      (aeval (AdjoinSimple.gen K c.φ)).toLinearMap
      (LinearMap.ker_eq_bot.2 fun a b e => w017261 c tr e)
    convert this using 1
    funext i; simp
  have hc : LinearIndependent K⟮c.φ⟯ (fun j : Fin c.G.natDegree => c.z ^ (j : ℕ)) :=
    (linearIndependent_pow c.z).comp (Fin.cast w795580.symm) (Fin.cast_injective _)
  have := linearIndependent_smul hb hc
  convert this using 1
  funext p; simp [mono, Algebra.smul_def]

theorem w471959 {R : Subring K} (p : ℕ × Fin c.G.natDegree) : mono c p ∈ gen R {c.φ, c.z} :=
  Subring.mul_mem _ (Subring.pow_mem _ (w551681 (by simp)) _) (Subring.pow_mem _ (w551681 (by simp)) _)

theorem w209627 {R : Subring K} (monic : c.G.Monic) (root : c.val c.G = 0) (hG : c.G ∈ T R)
    (n0 : c.G.natDegree ≠ 0) {y : L} (hy : y ∈ gen R {c.φ, c.z}) :
    ∃ (F : Finset (ℕ × Fin c.G.natDegree)) (a : _ → R), y = ∑ i ∈ F, algebraMap K L (a i) * mono c i := by
  obtain ⟨p, hp, rfl⟩ := w629478 c hy
  obtain ⟨r, hr, w795580, e⟩ := reduce c monic root hG hp
  rw [← e]
  set n := c.G.natDegree
  have hn : r.natDegree < n := by
    by_cases w575353 : r = 0
    · rw [w575353, natDegree_zero]; omega
    · exact natDegree_lt_natDegree w575353 w795580
  set N := (Finset.range n).sup (fun j => (r.coeff j).natDegree) + 1
  have hN : ∀ j ∈ Finset.range n, (r.coeff j).natDegree < N := fun j hj =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (r.coeff j).natDegree) hj)
  refine ⟨Finset.range N ×ˢ Finset.univ, fun i => ⟨(r.coeff i.2).coeff i.1, w468405.1 hr _ _⟩, ?_⟩
  have e1 : c.val r = ∑ j ∈ Finset.range n, aeval c.φ (r.coeff j) * c.z ^ j := by
    conv_lhs => rw [r.as_sum_range' n hn]
    simp only [w289150.val, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e1, Finset.sum_product, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_eq_sum_range' (hN j (Finset.mem_range.2 j.2)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mono, Algebra.smul_def, mul_assoc]

theorem w985743 {R : Subring K} {s t : Set L} {H : L} (hst : s ⊆ t) (hH : H ∈ gen R s) (h0 : H ≠ 0)
    (hinv : H⁻¹ ∈ t) (ht : t ⊆ insert H⁻¹ s) (y : L) :
    y ∈ gen R t ↔ ∃ n : ℕ, H ^ n * y ∈ gen R s := by
  constructor
  · intro hy
    let P : Subring L :=
      { carrier := {y | ∃ n : ℕ, H ^ n * y ∈ gen R s}
        mul_mem' := by
          rintro x y ⟨a, ha⟩ ⟨b, hb⟩
          refine ⟨a + b, ?_⟩
          have : H ^ (a + b) * (x * y) = (H ^ a * x) * (H ^ b * y) := by ring
          rw [this]; exact Subring.mul_mem _ ha hb
        one_mem' := ⟨0, by simpa using Subring.one_mem _⟩
        add_mem' := by
          rintro x y ⟨a, ha⟩ ⟨b, hb⟩
          refine ⟨a + b, ?_⟩
          have : H ^ (a + b) * (x + y) = H ^ b * (H ^ a * x) + H ^ a * (H ^ b * y) := by ring
          rw [this]
          exact Subring.add_mem _ (Subring.mul_mem _ (Subring.pow_mem _ hH _) ha)
            (Subring.mul_mem _ (Subring.pow_mem _ hH _) hb)
        zero_mem' := ⟨0, by simpa using Subring.zero_mem _⟩
        neg_mem' := by
          rintro x ⟨a, ha⟩
          exact ⟨a, by rw [mul_neg]; exact Subring.neg_mem _ ha⟩ }
    have hle : gen R t ≤ P := by
      refine w199476.2 ⟨fun a ha => ⟨0, by simpa using w394308 ha⟩, fun x hx => ?_⟩
      rcases Set.mem_insert_iff.1 (ht hx) with rfl | hx'
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact Subring.one_mem _⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact w551681 hx'⟩
    exact hle hy
  · rintro ⟨n, hn⟩
    have : y = H⁻¹ ^ n * (H ^ n * y) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
    rw [this]
    exact Subring.mul_mem _ (Subring.pow_mem _ (w551681 hinv) _) (w095858 le_rfl hst hn)

end w439130.v240138.w139103
