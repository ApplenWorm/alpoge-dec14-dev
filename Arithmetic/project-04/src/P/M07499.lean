import P.M91589

namespace w439130.w705092.v746865

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w187924 (A : Subalgebra k K) (s : K) : A ≤ v108557 A s := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private lemma w389097 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ v108557 A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private lemma w795625 {A : Subalgebra k K} {s x : K} (hs : s ∈ A) {e f : ℕ}
    (hef : e ≤ f) (h : s ^ e * x ∈ A) : s ^ f * x ∈ A := by
  have : s ^ f * x = s ^ (f - e) * (s ^ e * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hef]
  rw [this]
  exact A.mul_mem (A.pow_mem hs _) h

private lemma w399238 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0) (x : K) :
    x ∈ v108557 A s ↔ ∃ e : ℕ, s ^ e * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact A.one_mem⟩
      · exact ⟨0, by rwa [pow_zero, one_mul]⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨f, hf⟩ := hy
      refine ⟨e + f, ?_⟩
      rw [mul_add]
      exact A.add_mem (w795625 hs (by omega) he) (w795625 hs (by omega) hf)
    | mul x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨f, hf⟩ := hy
      refine ⟨e + f, ?_⟩
      have : s ^ (e + f) * (x * y) = (s ^ e * x) * (s ^ f * y) := by ring
      rw [this]
      exact A.mul_mem he hf
  · rintro ⟨e, he⟩
    have : x = (s ^ e * x) * s⁻¹ ^ e := by
      rw [inv_pow, mul_comm (s ^ e) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero e h0), mul_one]
    rw [this]
    exact Subalgebra.mul_mem _ (w187924 A s he) (Subalgebra.pow_mem _ (w389097 A s) _)

private lemma w509381 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0)
    [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (v108557 A s) := by
  let _ : Algebra A (v108557 A s) := (Subalgebra.inclusion (w187924 A s)).toRingHom.toAlgebra
  have : IsScalarTower k A (v108557 A s) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.Away (⟨s, hs⟩ : A) (v108557 A s) := by
    refine IsLocalization.Away.mk _ ?_ ?_ ?_
    · refine IsUnit.of_mul_eq_one ⟨s⁻¹, w389097 A s⟩ ?_
      apply Subtype.ext
      change s * s⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · rintro ⟨x, hx⟩
      obtain ⟨e, he⟩ := (w399238 hs h0 x).1 hx
      refine ⟨e, ⟨s ^ e * x, he⟩, ?_⟩
      apply Subtype.ext
      change x * s ^ e = s ^ e * x
      ring
    · intro a b hab
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, one_mul]
      exact Subtype.ext (congrArg Subtype.val hab :)
  have : Algebra.FormallySmooth A (v108557 A s) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (⟨s, hs⟩ : A))
  exact Algebra.FormallySmooth.comp k A (v108557 A s)

private lemma w465289 {A : Subalgebra k K} {s : K} (hs : s ∈ A) {n : ℕ}
    {z : Fin n → K}
    (hA : ∀ w ∈ A, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i))
    (w : K) (hw : w ∈ v108557 A s) : ∃ c : Fin n → K, (∀ i, c i ∈ v108557 A s) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · obtain ⟨c, hc, hD⟩ := hA s hs
      refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => ?_, ?_⟩
      · exact Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.pow_mem _ (w389097 A s) _))
          (w187924 A s (hc i))
      · rw [Derivation.leibniz_inv, hD, Finset.smul_sum]
        simp only [smul_smul]
    · obtain ⟨c, hc, hD⟩ := hA x hx
      exact ⟨c, fun i => w187924 A s (hc i), hD⟩
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨c + c', fun i => Subalgebra.add_mem _ (hc i) (hc' i), ?_⟩
    rw [map_add, hD, hD', ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, add_smul]
  | mul x y hxm w895458 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun i => x * c' i + y * c i, fun i => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' i)) (Subalgebra.mul_mem _ w895458 (hc i)), ?_⟩
    rw [Derivation.leibniz, hD, hD', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

private lemma w362689 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0) {n d : ℕ}
    {y : Fin d → K} {z : Fin n → K} {a : Fin n → ℕ} (h : w806482 k y A z a) :
    w806482 k y (v108557 A s) z a where
  mem i := ⟨w187924 A s (h.mem i).1, (h.mem i).2⟩
  span w hw := w465289 hs h.span w hw
  coprime i w hw hwz := by
    obtain ⟨e, he⟩ := (w399238 hs h0 w).1 hw
    obtain ⟨f, hf⟩ := (w399238 hs h0 _).1 hwz
    have h1 : s ^ (e + f) * w ∈ A := w795625 hs (by omega) he
    have h2 := w795625 hs (show f ≤ e + f by omega) hf
    have h3 := h.coprime i _ h1 (by
      have e1 : s ^ (e + f) * w * (∏ j ∈ Finset.univ.erase i, z j) / z i =
          s ^ (e + f) * ((w * ∏ j ∈ Finset.univ.erase i, z j) / z i) := by ring
      rw [e1]
      exact h2)
    exact (w399238 hs h0 _).2 ⟨e + f, by rwa [mul_div_assoc] at h3⟩
  monomial := by
    obtain ⟨l, hl, h1, h2, h3⟩ := h.monomial
    exact ⟨l, hl, fun j => w187924 A s (h1 j), w187924 A s h2, w187924 A s h3⟩

theorem w433961 : w390787 := by
  intro k K _ _ _ A s hs h0
  refine ⟨w399238 hs h0, fun hA => ?_, fun n d y z a h => w362689 hs h0 h⟩
  have := hA
  exact w509381 hs h0

end w439130.w705092.v746865
