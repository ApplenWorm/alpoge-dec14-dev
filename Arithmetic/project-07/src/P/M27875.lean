module
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
open Finset

namespace w601130

section Coeffs
variable {E M : Type} [CommRing E]

def w880566 (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem w223911 {g h : MvPolynomial M E} (hg : w880566 A g) (hh : w880566 A h) :
    w880566 A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem v433870 {g h : MvPolynomial M E} (hg : w880566 A g) (hh : w880566 A h) :
    w880566 A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem w012893 {a : E} (ha : a ∈ A) : w880566 A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem w575694 : w880566 A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact w012893 A.one_mem

theorem w652160 {g : MvPolynomial M E} (i : M) (hg : w880566 A g) :
    w880566 A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem w659086 {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, w880566 A (g x)) : w880566 A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem w037323 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : w880566 A g) : w880566 A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem w137034 [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : w880566 A g) : w880566 A (w669333 D g) := by
  classical
  unfold w669333
  refine w659086 fun i _ => w652160 i (w659086 fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem w692530 {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, w880566 A g → w880566 A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : w880566 A g) :
    w880566 A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem w386728 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, w880566 A g → w880566 A (δ g)) {f : MvPolynomial M E} (hf : w880566 A f) (m : ℕ) :
    w880566 A (PowerSeries.coeff m (v224228 δ f)) := by
  unfold v224228
  rw [PowerSeries.coeff_mk]
  exact w037323 hq _
    (w692530 (fun g hg => w223911 (hδ g hg) (v433870 hf hg)) m w575694)

theorem w411534 [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : w669333 D g = 0 := by
  unfold w669333
  simp [h]

theorem w617197 [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    w669333 D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold w669333
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section w569116
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type}
  [DecidableEq ι] {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

theorem w584761 (j j' : 𝓑.v185394) :
    Y.pd (.inl j') (Y.v901826 (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [v938478.v901826, map_sub, Y.w286263, Y.w871231, P.w981607]
  split_ifs with h h' h'
  · rw [𝓑.w308399, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem w218621 (j : 𝓑.v185394) (l : ι) : Y.pd (.inl j) (Y.v901826 (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, v938478.v901826, map_sub, Y.w286263, Y.w871231, P.w981607]
  simp

theorem w286093 (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem w404036 (𝒪 : w262670 Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.w178487 l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.v798554 l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    w880566 (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0)) := by
  refine w659086 fun i _ => w652160 i (w012893 ?_)
  by_cases w573381 : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := w573381
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have w713276 : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [v938478.w178487, w713276] using hreg (p i) 0 l
  · exact hoff _ _ _ w573381

variable [CharZero k]

def w347238 (s : 𝓑.v185394 → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem w030091 (s : 𝓑.v185394 → P.L) (g : Y.E) :
    w347238 Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [w347238, Algebra.smul_def]

theorem w295264 (𝒪 : w262670 Y) (s : 𝓑.v185394 → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    w347238 Y s a ∈ 𝒪.O l := by
  rw [w030091]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.w050415 _ l a ha) _

theorem w066330 (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = w669333 (fun i => ⇑(w347238 Y (v688224 P (p i)))) g) :
    Y.w767877 p = v224228 δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0)) := by
  unfold v938478.w767877
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [w030091]

theorem w700604 (𝒪 : w262670 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = w669333 (fun i => ⇑(w347238 Y (v688224 P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : w880566 (𝒪.O l).toSubring f) (m : ℕ) :
    w880566 (𝒪.O l).toSubring (PowerSeries.coeff m (v224228 δ f)) :=
  w386728 (fun q _ ha => w286093 Y _ q ha)
    (fun g hg => (hδ g).symm ▸ w137034 (fun _ _ ha => w295264 Y 𝒪 _ l ha) hg) hf m

theorem w003753 (𝒪 : w262670 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = w669333 (fun i => ⇑(w347238 Y (v688224 P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : w880566 (𝒪.O l).toSubring g) :
    w880566 (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  w692530
    (fun g hg => (hδ g).symm ▸ w137034 (fun _ _ ha => w295264 Y 𝒪 _ l ha) hg) m hg

theorem w095126 (hT : w261602) (𝒪 : w262670 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = w669333 (fun i => ⇑(w347238 Y (v688224 P (p i)))) g)
    (hq : ∀ l j, Y.v798554 l 0 + v688224 P l j • (Y.v901826 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.v185394) (m : ℕ) (β : M →₀ ℕ) :
    Y.v901826 (.inl j) * (PowerSeries.coeff m
      (v224228 δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0)))).coeff β ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.v901826 (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(v688224 P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.w405222 _
  have w035517 : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, w617197 (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, w030091]
    congr 2
    simp only [z, w584761, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0 + v688224 P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : w880566 (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact w659086 fun i _ => w652160 i (w012893 (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine w659086 (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 w035517]
  exact v433870 (w037323 (fun q _ ha => w286093 Y _ q ha) _
    (w003753 Y 𝒪 p hδ _ _ (w012893 (𝒪.w486123 _))))
    (w700604 Y 𝒪 p hδ _ hA _)

theorem w391324 (hT : w261602) (𝒪 : w262670 Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = w669333 (fun i => ⇑(w347238 Y (v688224 P (p i)))) g)
    (hreg : ∀ l n i, Y.w178487 l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      v224228 δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.v798554 (p l) 0)) =
        w968657 (MvPolynomial.X i * MvPolynomial.C (Y.v901826 (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.v901826 (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.v798554 (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.w178487 (p l) 0 (p i)) := by
    simp only [f, v938478.w178487, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine w411534 fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [w030091]
      simp [w, w218621]
    · exact map_zero _
  refine ⟨v224228 δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine w700604 Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact w659086 fun l _ => w652160 l (w012893 (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end w569116

end w601130

open w601130 in
theorem w462256 : w601130 := by
  intro hT hP w717890 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := w717890 k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => w347238 Y (v688224 P (p i))).1
  rw [w066330 Y p hδ]
  exact ⟨fun m β v hj hi => w700604 Y 𝒪 p hδ v (w404036 Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => w095126 Y hT 𝒪 p hδ hq j m β, w391324 Y hT 𝒪 p hδ hreg⟩

end w387988.w897473
