import P.M69338

open scoped BigOperators Pointwise
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}

private theorem w266792 (c : ℤ) : w548559.w265716 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using w548559.w265716.v665726
  | succ i ih => simpa using ih.add w548559.w265716.v122109
  | pred i ih => simpa [sub_eq_add_neg] using ih.add w548559.w265716.v122109.v480196

private theorem w693423 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, w548559.w265716 Φ (γ v) m (f v)) :
    w548559.w265716 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w548559.w265716.v122109
  | insert v t w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section w212161

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def w116247 (N : ℤ) : Set (v174850 (fun _ : w443265 ι φ s => n)) :=
  {a | (w223043 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = w189267 ∧ 0 < v.1.2}

private def w042255 : w548559.w560912 (v129527 K (fun _ : w443265 ι φ s => n)) where
  F N := (restrictSupport K (w116247 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : v129527 K (fun _ : w443265 ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [w116247, w223043]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (w116247 (ι := ι) (φ := φ) (s := s) p n k τ x +
        w116247 p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [w223043] using add_le_add ha₁ hb₁, fun v w573381 => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using w573381)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem w258457 {N : ℤ} {F : v129527 K (fun _ : w443265 ι φ s => n)} :
    F ∈ (w042255 p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ w116247 (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem w832449 :
    Monotone (w042255 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [w258457] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem w110015 (m : ℕ) :
    w548559.w265716 (w042255 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (w385398 p K n) := by
  classical
  intro j _
  rw [w385398, WittVector.coeff_mk]
  split_ifs with h
  · rw [w258457]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(w189267, j), h.2⟩ : v973332 (fun _ : w443265 ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v w573381 => ?_⟩
    · change (w223043 p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [w223043]
      erw [Finsupp.weight_single]
      simp [w931646, w189267]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 w573381
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem w801217 (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (w658790 (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      w603586 p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : v174850 (fun _ : w443265 ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = w189267 ∧ 0 < v.1.2} := by
  have hb : w548559.w265716 (w042255 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (w658790 p K n m) := by
    refine w548559.w265716.v078602 fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((w266792 _).mul (((w110015 j).pow i).mono w832449
      (by simpa using hi'))).v712382 (zero_add _)
  have h := w258457.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end w212161

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def w557560 (v : v973332 (fun _ : w443265 ι φ s => n)) : ℤ :=
  (w931646 n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def w381283 : w548559.w560912 (v129527 K (fun _ : w443265 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (w557560 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem w419276 {F : v129527 K (fun _ : w443265 ι φ s => n)}
    {N : ℕ} (h : F ∈ (w381283 p K n k τ).F N) : F ∈ w128963 p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, w557560, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem w753978 (l : w443265 ι φ s) (m : ℕ) :
    w548559.w265716 (w381283 p K n k τ) (w931646 n k τ l) m
      (w317477 p (fun _ : w443265 ι φ s => n) K l) := by
  intro j _
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (w557560 p n k τ) _ _
    convert isWeightedHomogeneous_X K (w557560 p n k τ)
      (⟨(l, j), h⟩ : v973332 (fun _ : w443265 ι φ s => n)) using 1
    simp [w557560]
  · exact zero_mem _

end Relation

theorem w548762 (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (w362266 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      w128963 p (w080701.w702044 p) n k τ (w940087 (w445442 n k τ) (ρ i) * p ^ j) := by
  classical
  refine w419276 ?_
  have key : w548559.w265716 (w381283 p (w080701.w702044 p) n k τ)
      (w940087 (w445442 n k τ) (ρ i) : ℤ) j
      (w362266 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [w362266, w290052, v089293, map_sum]
    refine w548559.w265716.v078602 fun a ha => ?_
    have hwt : Finsupp.weight (w445442 n k τ) a ≤ w940087 (w445442 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (w445442 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((w266792 _).mul (w693423 _ _ _ (fun v => (w931646 n k τ v : ℤ))
      fun v _ => w753978 v j)).v712382 ?_
    have hw : Finsupp.weight (w931646 (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single w189267
          (w940087 (w445442 n k τ) (ρ i) - Finsupp.weight (w445442 n k τ) a)) =
        w940087 (w445442 n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (w445442 n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : w443265 ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (w931646 n k τ v : ℤ) =
          (Finsupp.weight (w931646 n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end w403962.w089526
