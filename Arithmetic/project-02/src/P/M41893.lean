import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def w731894 (y : A) : Prop := ∀ i, e.repr y i ∈ K

def w022258 (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ w731894 e K w}

variable {e K}

namespace w731894

private theorem v665726 : w731894 e K 0 := fun i => by simp

private theorem add {y z : A} (hy : w731894 e K y) (hz : w731894 e K z) : w731894 e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem v121055 {y z : A} (hy : w731894 e K y) (hz : w731894 e K z) : w731894 e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : w731894 e K y) : w731894 e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem v078602 {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, w731894 e K (v j)) :
    w731894 e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (w731894 e K) (fun _ _ => add) v665726 h

private theorem v469795 (j : ι) : w731894 e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end w731894

private theorem w529390 (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem w731894.mul (hm : ∀ i j, w731894 e K (e i * e j)) {y z : A} (hy : w731894 e K y)
    (hz : w731894 e K z) : w731894 e K (y * z) := by
  rw [← w529390 e y, ← w529390 e z, Finset.sum_mul_sum]
  refine w731894.v078602 fun i _ => w731894.v078602 fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact w731894.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem w145994 : w022258 e K ⊤ := fun y _ => by
  rw [← w529390 e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, w731894.v469795 i⟩)

private theorem w654511 (h₁ : w731894 e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    w022258 e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← w529390 e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, w529390]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (w731894.v469795 i).v121055 (w731894.smul (hx i) h₁)

private theorem w022258.mul (hm : ∀ i j, w731894 e K (e i * e j)) {I J : Ideal A}
    (hI : w022258 e K I) (w513829 : w022258 e K J) : w022258 e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (w513829 b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, w573381, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 w573381.1, hu.2.mul hm w573381.2⟩

private theorem w022258.pow (hm : ∀ i j, w731894 e K (e i * e j)) {I : Ideal A}
    (hI : w022258 e K I) (n : ℕ) : w022258 e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact w145994
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem w723491 (h₁ : w731894 e K 1) (hm : ∀ i j, w731894 e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    w022258 e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((w654511 h₁ x hx).pow hm m).mul hm ((w654511 h₁ x' hx').pow hm n)

def w598649 (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem w931103 {I : Ideal A} {y : A} : y ∈ w598649 I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [w598649, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem w216144 (h₁ : w731894 e K 1) {I : Ideal A} (hI : w022258 e K I) :
    Submodule.span ℂ {w | w ∈ w598649 I ∧ w731894 e K w} = Subalgebra.toSubmodule (w598649 I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := w931103.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨w931103.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w598649 I).one_mem, h₁⟩)

theorem w676006 {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (w598649 I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have w441061 : Subalgebra.toSubmodule (w598649 I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [w441061, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end w439130.w705092.w742786
