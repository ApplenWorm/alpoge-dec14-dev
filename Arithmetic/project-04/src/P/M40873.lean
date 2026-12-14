import P.M43419

noncomputable section

open w439130.V.w052580

namespace w439130.w772194.w015177

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (n : ℕ)

def w396313 (S : Set K) (w : ⋀[K]^n (Ω[K⁄k])) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin n → K), (∀ a, c a ∈ S) ∧ (∀ a i, z a i ∈ S) ∧
    w = ∑ a, c a • w172914 k n (z a)

variable {k n} {O : ValuationSubring K}

theorem w607488 : w396313 k n (O : Set K) 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

theorem w396313.add {w w' : ⋀[K]^n (Ω[K⁄k])} (h : w396313 k n (O : Set K) w)
    (h' : w396313 k n (O : Set K) w') : w396313 k n (O : Set K) (w + w') := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  obtain ⟨t', c', z', hc', hz', rfl⟩ := h'
  refine ⟨t + t', Fin.append c c', Fin.append z z', fun a => ?_, fun a i => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [hc, hc']
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [hz, hz']
  · simp [Fin.sum_univ_add]

theorem w065569 {ι : Type} (s : Finset ι) (f : ι → ⋀[K]^n (Ω[K⁄k]))
    (h : ∀ a ∈ s, w396313 k n (O : Set K) (f a)) : w396313 k n (O : Set K) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w607488
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem w396313.smul {w : ⋀[K]^n (Ω[K⁄k])} {d : K} (hd : d ∈ O)
    (h : w396313 k n (O : Set K) w) :
    w396313 k n (O : Set K) (d • w) := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  exact ⟨t, fun a => d * c a, z, fun a => mul_mem hd (hc a), hz,
    by simp [Finset.smul_sum, smul_smul]⟩

theorem w548413 {z : Fin n → K} (hz : ∀ i, z i ∈ O) :
    w396313 k n (O : Set K) (w172914 k n z) :=
  ⟨1, fun _ => 1, fun _ => z, fun _ => O.one_mem, fun _ => hz, by simp⟩

theorem w265424 {m : ℕ} {w : ⋀[K]^n (Ω[K⁄k])} {d : K} (hd : d ∈ O)
    (h : w396313 k n (O : Set K) w) :
    w818004 k n m (O : Set K)
      (d • PiTensorProduct.tprod K fun _ : Fin m => w : w187923 k K n m) := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  let e := Fintype.equivFin (Fin m → Fin t)
  refine ⟨Fintype.card (Fin m → Fin t), fun a => d * ∏ i, c (e.symm a i), fun a i => z (e.symm a i),
    fun a => mul_mem hd (prod_mem fun i _ => hc _), fun a i j => hz _ _, ?_⟩
  have hsum := (PiTensorProduct.tprod K).map_sum
    fun (_ : Fin m) (a : Fin t) => c a • w172914 k n (z a)
  simp only [MultilinearMap.map_smul_univ] at hsum
  rw [hsum, Finset.smul_sum]
  simp only [smul_smul]
  exact (e.symm.sum_comp fun r => (d * ∏ i, c (r i)) •
    (PiTensorProduct.tprod K fun i => w172914 k n (z (r i)) : w187923 k K n m)).symm

end w439130.w772194.w015177
