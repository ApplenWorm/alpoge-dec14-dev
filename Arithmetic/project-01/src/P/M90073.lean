module
public import P.M01925
import Mathlib.Tactic.LinearCombination

public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Matrix

section Realize

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

private abbrev w391317 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  w692027 i τ (Equiv.refl _) (fun _ => 1) ρ k z

omit [Field F] [Algebra L F] in
private lemma w619381 (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔
      ∀ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P = 0 := by
  rw [w798904, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P
  have hi : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hi] at h
  exact Iff.of_eq (congrArg (· = (0 : ℂ)) h)

private lemma w059980 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ) (P Q : MvPolynomial (w935068 g M) L) (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q ≠ 0 ∧
      w391317 i τ ρ (ρ P / ρ Q) z =
        MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P /
          MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q := by
  have hnot : ∀ R, ρ R ≠ 0 → R ∉ w798904 L i τ M := fun R hR hmem =>
    hR (RingHom.mem_ker.mp (hρ ▸ hmem))
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨hQ', hPQ⟩ := hex.choose_spec
  have w168253 : P * hex.choose.2 - hex.choose.1 * Q ∈ w798904 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff hQ hQ').mp hPQ
  have w167635 := (w619381 _).mp w168253
  filter_upwards [w115381 g M τ hτ L i Q (hnot Q hQ),
    w115381 g M τ hτ L i hex.choose.2 (hnot _ hQ')] with z h₁ h₂
  refine ⟨h₁, ?_⟩
  have h₃ := w167635 z
  simp only [eval₂_sub, eval₂_mul] at h₃
  simp only [w391317, w692027, hex, ↓reduceDIte, w029429, Equiv.refl_apply,
    one_mul]
  rw [div_eq_div_iff h₂ h₁]
  linear_combination -h₃

private lemma w137020 {hM : 0 < M}
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    (k : F) (hk : k ∈ w508860 hM ρ) :
    ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ k = ρ P / ρ Q := by
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨X c, _, h₀, rfl⟩
  | algebraMap a =>
    refine ⟨C a, 1, by simp, ?_⟩
    rw [map_one, div_one, algHom_C]
  | add x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h₁ h₂]
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]

end Realize


section Ring

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma w528844 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    (k₁ k₂ : w508860 hM ρ) :
    ∀ᵐ z, w391317 i τ ρ ((k₁ * k₂ : w508860 hM ρ) : F) z =
      w391317 i τ ρ (k₁ : F) z * w391317 i τ ρ (k₂ : F) z := by
  obtain ⟨P₁, Q₁, h₁, e₁⟩ := w137020 h₀ (k₁ : F) k₁.2
  obtain ⟨P₂, Q₂, h₂, e₂⟩ := w137020 h₀ (k₂ : F) k₂.2
  have h₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₁ h₂
  filter_upwards [w059980 hτ w115381 hρ (P₁ * P₂) _ h₁₂,
    w059980 hτ w115381 hρ P₁ Q₁ h₁, w059980 hτ w115381 hρ P₂ Q₂ h₂]
    with z h h₁' h₂'
  have e : ((k₁ * k₂ : w508860 hM ρ) : F) = ρ (P₁ * P₂) / ρ (Q₁ * Q₂) := by
    rw [IntermediateField.coe_mul, e₁, e₂, map_mul, map_mul, div_mul_div_comm]
  rw [e, h.2, e₁, h₁'.2, e₂, h₂'.2, eval₂_mul, eval₂_mul, div_mul_div_comm]

private lemma w917922 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    (k₁ k₂ : w508860 hM ρ) :
    ∀ᵐ z, w391317 i τ ρ ((k₁ + k₂ : w508860 hM ρ) : F) z =
      w391317 i τ ρ (k₁ : F) z + w391317 i τ ρ (k₂ : F) z := by
  obtain ⟨P₁, Q₁, h₁, e₁⟩ := w137020 h₀ (k₁ : F) k₁.2
  obtain ⟨P₂, Q₂, h₂, e₂⟩ := w137020 h₀ (k₂ : F) k₂.2
  have h₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₁ h₂
  filter_upwards [w059980 hτ w115381 hρ (P₁ * Q₂ + Q₁ * P₂) _ h₁₂,
    w059980 hτ w115381 hρ P₁ Q₁ h₁, w059980 hτ w115381 hρ P₂ Q₂ h₂]
    with z h h₁' h₂'
  have e : ((k₁ + k₂ : w508860 hM ρ) : F) = ρ (P₁ * Q₂ + Q₁ * P₂) / ρ (Q₁ * Q₂) := by
    rw [IntermediateField.coe_add, e₁, e₂, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ h₁ h₂]
  rw [e, h.2, e₁, h₁'.2, e₂, h₂'.2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul,
    div_add_div _ _ h₁'.1 h₂'.1]

private lemma w337135 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ) : ∀ᵐ z, w391317 i τ ρ (0 : F) z = 0 := by
  filter_upwards [w059980 hτ w115381 hρ 0 1 (by simp)] with z h
  rw [show (0 : F) = ρ 0 / ρ 1 by simp, h.2, eval₂_zero, zero_div]

private lemma w471657 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ) : ∀ᵐ z, w391317 i τ ρ (1 : F) z = 1 := by
  filter_upwards [w059980 hτ w115381 hρ 1 1 (by simp)] with z h
  rw [show (1 : F) = ρ 1 / ρ 1 by simp, h.2, eval₂_one, div_one]

private lemma w701283 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (k : ι → w508860 hM ρ) :
    ∀ᵐ z, w391317 i τ ρ ((∑ j ∈ s, k j : w508860 hM ρ) : F) z =
      ∑ j ∈ s, w391317 i τ ρ (k j : F) z := by
  induction s using Finset.induction_on with
  | empty => simpa using w337135 hτ w115381 hρ
  | insert j s hj ih =>
    filter_upwards [ih, w917922 hτ w115381 hρ h₀ (k j) (∑ j ∈ s, k j)] with z h₁ h₂
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h₂, h₁]

private lemma w209801 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (k : ι → w508860 hM ρ) :
    ∀ᵐ z, w391317 i τ ρ ((∏ j ∈ s, k j : w508860 hM ρ) : F) z =
      ∏ j ∈ s, w391317 i τ ρ (k j : F) z := by
  induction s using Finset.induction_on with
  | empty => simpa using w471657 hτ w115381 hρ
  | insert j s hj ih =>
    filter_upwards [ih, w528844 hτ w115381 hρ h₀ (k j) (∏ j ∈ s, k j)] with z h₁ h₂
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h₂, h₁]

private lemma w613091 (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    (k : w508860 hM ρ) (n : ℕ) :
    ∀ᵐ z, w391317 i τ ρ ((k ^ n : w508860 hM ρ) : F) z =
      w391317 i τ ρ (k : F) z ^ n := by
  simpa [Finset.prod_const] using w209801 hτ w115381 hρ h₀ (Finset.range n) fun _ => k

end Ring

section Disjoint

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

private lemma w278693 {ι X : Type} [Fintype ι] [AddCommMonoid X] (s : Finset ι)
    (f : ι → X) (hf : ∀ j ∉ s, f j = 0) :
    ∑ k : Fin s.card, f (s.equivFin.symm k) = ∑ j, f j := by
  rw [Fintype.sum_equiv s.equivFin.symm (fun k => f (s.equivFin.symm k)) (fun x : s => f x)
    (fun _ => rfl), Finset.sum_coe_sort s f]
  exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hf j hj)

private lemma w112141 (hM : 0 < M) (hτ : w137641 τ) (w115381 : w590119)
    (hρ : w099430 L i τ M F ρ)
    (w418712 : ∀ (n : ℕ) (r : Fin n → w508860 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * w391317 i τ ρ ((r j : w508860 hM ρ) : F) z = 0) →
        ∃ e : Fin n → w508860 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) ≠ 0)
    (b : w935068 g M) (φ : w837537 hM ρ b →+* ℂ)
    (hφ : ∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
      ∀ᵐ z, w391317 i τ ρ (((k : w508860 hM ρ)) : F) z = φ k)
    {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → w837537 hM ρ b) (s : Finset ι) :
    ∀ c : ι → ℂ, (∀ j ∉ s, c j = 0) →
      (∀ᵐ z, ∑ j, c j * w391317 i τ ρ ((r j : w508860 hM ρ) : F) z = 0) →
        ∑ j, c j * φ (r j) = 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hcs hae
  by_cases hc : c = 0
  · simp [hc]
  have hc' : (fun k => c (s.equivFin.symm k)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    have hjs : j ∈ s := by by_contra h; exact hj (hcs j h)
    intro h
    apply hj
    have := congrFun h (s.equivFin ⟨j, hjs⟩)
    simpa using this
  have w047237 : ∀ᵐ z, ∑ k, c (s.equivFin.symm k) *
      w391317 i τ ρ ((r (s.equivFin.symm k) : w508860 hM ρ) : F) z = 0 := by
    filter_upwards [hae] with z hz
    rw [← hz]
    exact w278693 s
      (fun j => c j * w391317 i τ ρ ((r j : w508860 hM ρ) : F) z)
      (fun j hj => by simp [hcs j hj])
  obtain ⟨E, w998288, w076856, w691889⟩ :=
    w418712 s.card (fun k => (r (s.equivFin.symm k) : w508860 hM ρ))
      (fun k => c (s.equivFin.symm k)) hc' w047237
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp w076856
  set j₀ : ι := (s.equivFin.symm k₀ : ι)
  have w095346 : j₀ ∈ s := (s.equivFin.symm k₀).2
  let f : ι → w508860 hM ρ := fun j =>
    if h : j ∈ s then E (s.equivFin ⟨j, h⟩) / E k₀ else 0
  have hfe : ∀ k, f (s.equivFin.symm k) = E k / E k₀ := fun k => by
    simp [f]
  have hf₀ : f j₀ = 1 := by rw [hfe, div_self hk₀]
  have w596599 : ∀ j ∉ s, f j = 0 := fun j hj => by simp [f, hj]
  have w484510 : ∀ j, IsAlgebraic L (f j) := by
    intro j
    by_cases hj : j ∈ s
    · have h₁ := (mem_algebraicClosure_iff (F := L)).mpr (w998288 (s.equivFin ⟨j, hj⟩))
      have h₂ := (mem_algebraicClosure_iff (F := L)).mpr (w998288 k₀)
      simpa [f, hj] using mem_algebraicClosure_iff.mp (div_mem h₁ h₂)
    · simpa [f, hj] using (isAlgebraic_zero : IsAlgebraic L (0 : w508860 hM ρ))
  let w971688 : ι → w837537 hM ρ b := fun j =>
    ⟨f j, Algebra.subset_adjoin (Set.mem_union_left _ (w484510 j))⟩
  have w030415 : ∑ j, f j * (r j : w508860 hM ρ) = 0 := by
    rw [← w278693 s (fun j => f j * (r j : w508860 hM ρ))
      (fun j hj => by simp [w596599 j hj])]
    simp only [hfe, div_eq_inv_mul, mul_assoc]
    rw [← Finset.mul_sum, w691889, mul_zero]
  have w591984 : ∑ j, w971688 j * r j = 0 := by
    apply Subtype.ext
    simpa [w971688] using w030415
  have w745081 : ∀ᵐ z, ∑ j, φ (w971688 j) *
      w391317 i τ ρ ((r j : w508860 hM ρ) : F) z = 0 := by
    have w264725 : ∀ᵐ z, ∀ j, w391317 i τ ρ ((w971688 j : w508860 hM ρ) : F) z =
        φ (w971688 j) := ae_all_iff.mpr fun j => hφ (w971688 j) (w484510 j)
    have hmul : ∀ᵐ z, ∀ j, w391317 i τ ρ
        ((f j * (r j : w508860 hM ρ) : w508860 hM ρ) : F) z =
        w391317 i τ ρ (f j : F) z *
          w391317 i τ ρ ((r j : w508860 hM ρ) : F) z :=
      ae_all_iff.mpr fun j => w528844 hτ w115381 hρ h₀ _ _
    filter_upwards [w264725, hmul, w701283 hτ w115381 hρ h₀ Finset.univ
      (fun j => f j * (r j : w508860 hM ρ)), w337135 hτ w115381 hρ]
      with z h₁ h₂ h₃ h₄
    rw [w030415, IntermediateField.coe_zero, h₄] at h₃
    rw [h₃]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₂ j, ← h₁ j]
  set c' : ι → ℂ := fun j => c j - c j₀ * φ (w971688 j)
  have w953194 : ∀ j ∉ s.erase j₀, c' j = 0 := by
    intro j hj
    by_cases w610183 : j = j₀
    · subst w610183
      have : w971688 j₀ = 1 := Subtype.ext hf₀
      simp [c', this]
    · have hjs : j ∉ s := fun h => hj (Finset.mem_erase.mpr ⟨w610183, h⟩)
      have : w971688 j = 0 := Subtype.ext (w596599 j hjs)
      simp [c', this, hcs j hjs]
  have w775793 : ∀ᵐ z, ∑ j, c' j *
      w391317 i τ ρ ((r j : w508860 hM ρ) : F) z = 0 := by
    filter_upwards [hae, w745081] with z h₁ h₂
    simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h₁, h₂,
      mul_zero, sub_zero]
  have w680186 := ih (s.erase j₀) (Finset.erase_ssubset w095346) c' w953194 w775793
  have w732988 : ∑ j, φ (w971688 j) * φ (r j) = 0 := by
    simpa [map_sum, map_mul] using congrArg φ w591984
  simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, w732988,
    mul_zero, sub_zero] at w680186
  exact w680186

end Disjoint

section Periodic

variable {g M : ℕ}

private lemma w749189 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  have h : x ᵥ* τ = τ *ᵥ x := by simpa [hτ.eq] using vecMul_transpose τ x
  rw [dotProduct_mulVec, h, dotProduct_comm]

private lemma w204715 (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (v : Fin g → ℤ) (z : Fin g → ℂ) (c : w935068 g M) :
    w304546 M τ (z + τ *ᵥ fun j => ((M * v j : ℤ) : ℂ)) c =
      Complex.exp (-(Real.pi * Complex.I * ((fun j => ((M * v j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => ((M * v j : ℤ) : ℂ))) -
        2 * Real.pi * Complex.I * ((fun j => ((M * v j : ℤ) : ℂ)) ⬝ᵥ z)) *
        w304546 M τ z c := by
  simp only [w304546]
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (fun j => (M : ℤ) * v j)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  set m : Fin g → ℂ := fun j => ((M * v j : ℤ) : ℂ) with hm
  set U : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hU
  set B : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hB
  have h₁ : (fun j => (((Equiv.addRight fun j => (M : ℤ) * v j) n j : ℤ) : ℂ) +
      ((c.1 j : ℕ) : ℂ) / M) = U + m := by
    funext j
    simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add, U, m]
    ring
  have h₂ : (fun j => (z + τ *ᵥ m) j + ((c.2 j : ℕ) : ℂ) / M) = z + τ *ᵥ m + B := rfl
  have h₃ : (fun j => z j + ((c.2 j : ℕ) : ℂ) / M) = z + B := rfl
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have w172686 : m ⬝ᵥ B = ((∑ j, v j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, m, B]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hsym := w749189 hτ U m
  rw [h₁, h₂, h₃]
  refine ⟨-(∑ j, v j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  push_cast at w172686 ⊢
  linear_combination (Real.pi * Complex.I) * hsym - (2 * Real.pi * Complex.I) * w172686

end Periodic

section w924271

variable {g M : ℕ}

private lemma w123930 (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (j₀ : Fin g) {P : MvPolynomial (w935068 g M) ℂ}
    (hP : P ∈ w798904 ℂ (RingHom.id ℂ) τ M) (z : Fin g → ℂ) (t : ℂ) :
    MvPolynomial.eval (fun c => w304546 M τ z c * t) P = 0 := by
  set q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun c => Polynomial.C (w304546 M τ z c) * Polynomial.X) P with w072005
  have hq : ∀ t, q.eval t = MvPolynomial.eval (fun c => w304546 M τ z c * t) P := by
    intro t
    have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun c => Polynomial.C (w304546 M τ z c) * Polynomial.X) P
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    rw [hC] at h
    change Polynomial.evalRingHom t q = MvPolynomial.eval₂ (RingHom.id ℂ) _ P
    rw [w072005, h]
    congr 1
    funext c
    simp
  let m : ℕ → Fin g → ℂ := fun k j => ((M * (Pi.single j₀ (k : ℤ) : Fin g → ℤ) j : ℤ) : ℂ)
  let e : ℕ → ℂ := fun k => Complex.exp (-(Real.pi * Complex.I * (m k ⬝ᵥ τ *ᵥ m k)) -
    2 * Real.pi * Complex.I * (m k ⬝ᵥ z))
  have w432456 : ∀ k, q.IsRoot (e k) := by
    intro k
    rw [Polynomial.IsRoot.def, hq]
    have hθ : (fun c => w304546 M τ z c * e k) =
        fun c => w304546 M τ (z + τ *ᵥ m k) c := by
      funext c
      rw [w204715 hM hτ.1, mul_comm]
    rw [hθ]
    exact (w619381 P).mp hP _
  have hinf : (Set.range e).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := (hfin.image (fun w : ℂ => ‖w‖)).bddAbove
    have hbound : ∀ k, ‖e k‖ ≤ R := fun k => hR ⟨e k, ⟨k, rfl⟩, rfl⟩
    have hs : 0 < (τ j₀ j₀).im := by simpa using hτ.2.diag_pos (i := j₀)
    have hm : ∀ k, m k = Pi.single j₀ (((M : ℝ) * k : ℝ) : ℂ) := by
      intro k
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [m]
      · simp [m, hj]
    have hnorm : ∀ k, ‖e k‖ = Real.exp (Real.pi * ((M : ℝ) * k) ^ 2 * (τ j₀ j₀).im +
        2 * Real.pi * ((M : ℝ) * k) * (z j₀).im) := by
      intro k
      simp only [e, Complex.norm_exp, hm]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
      ring
    set s := (τ j₀ j₀).im
    set u := (z j₀).im
    have hπ := Real.pi_pos
    set A := (2 * Real.pi * |u| + |R| + 1) / (Real.pi * s)
    have hA : Real.pi * s * A = 2 * Real.pi * |u| + |R| + 1 := by
      simp only [A]
      field_simp
    set k : ℕ := ⌈A⌉₊ + 1
    have w976842 : A ≤ k := by
      have := Nat.le_ceil A
      simp only [k]
      push_cast
      linarith
    have w578897 : (1 : ℝ) ≤ k := by
      simp only [k]
      push_cast
      linarith [(Nat.cast_nonneg ⌈A⌉₊ : (0 : ℝ) ≤ ⌈A⌉₊)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hx1 : (1 : ℝ) ≤ (M : ℝ) * k := by nlinarith
    have hxk : (k : ℝ) ≤ (M : ℝ) * k := by nlinarith
    have hxA : 2 * Real.pi * |u| + |R| + 1 ≤ Real.pi * s * ((M : ℝ) * k) := by
      rw [← hA]
      exact mul_le_mul_of_nonneg_left (w976842.trans hxk) (by positivity)
    have hle := (Real.add_one_le_exp _).trans ((hnorm k).symm.le.trans (hbound k))
    have hx0 : (0 : ℝ) ≤ (M : ℝ) * k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxA hx0, mul_nonneg hx0
      (by linarith [neg_abs_le u] : (0 : ℝ) ≤ |u| + u), le_abs_self R, abs_nonneg R]
  have w190203 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    (hinf.mono (by rintro _ ⟨k, rfl⟩; exact w432456 k))
  rw [← hq, w190203, Polynomial.eval_zero]

end w924271

theorem w136081 : w995227 := by
  intro w990699 _ w115381 w330560 w418712 g
  obtain ⟨M₁, hM₁, w144644⟩ := w330560 g
  obtain ⟨M₂, hM₂, hIn⟩ := w418712 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ _ hφ => ?_⟩
  have hd₁ : M₁ ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hd₂ : M₂ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hX : ∀ c, ρ (X c) ≠ 0 := by
    intro c h
    obtain ⟨z, hz⟩ := w990699 g M τ hτ c
    have hmem : (X c : MvPolynomial (w935068 g M) L) ∈ w798904 L i τ M := by
      rw [← hρ]
      exact RingHom.mem_ker.mpr h
    exact hz (by simpa using (w619381 _).mp hmem z)
  have h₀ := hX ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))
  have w721131 : ∀ c, (w944897 hM ρ c : F) =
      ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) := fun c => rfl
  have hxb : w944897 hM ρ b ≠ 0 := by
    intro h
    have h' := congrArg (fun k : w508860 hM ρ => (k : F)) h
    simp only [w721131, IntermediateField.coe_zero] at h'
    exact div_ne_zero (hX b) h₀ h'
  let T : w935068 g M → w837537 hM ρ b := fun c =>
    ⟨w944897 hM ρ c / w944897 hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩
  have w789912 : φ (T b) = 1 := by
    rw [show T b = 1 from Subtype.ext (div_self hxb), map_one]
  have w736504 : ∀ c, ((T c : w508860 hM ρ) : F) = ρ (X c) / ρ (X b) := by
    intro c
    simp only [T, IntermediateField.coe_div, w721131]
    rw [div_div_div_cancel_right₀ h₀]
  change ∃ z, w304546 M τ z b ≠ 0 ∧
    ∀ c, φ (T c) = w304546 M τ z c / w304546 M τ z b
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · obtain ⟨z, hz⟩ := w990699 g M τ hτ b
    refine ⟨z, hz, fun c => ?_⟩
    obtain rfl : c = b := Subsingleton.elim _ _
    rw [w789912, div_self hz]
  obtain ⟨j₀⟩ := hg
  have hrel : ∀ P ∈ w798904 ℂ (RingHom.id ℂ) τ M,
      MvPolynomial.eval (fun c => φ (T c)) P = 0 := by
    intro P hP
    have w295639 : ∀ α : w935068 g M →₀ ℕ, ∏ c, φ (T c) ^ α c = φ (∏ c, T c ^ α c) := by
      intro α
      simp [map_prod, map_pow]
    rw [MvPolynomial.eval_eq']
    simp only [w295639]
    rw [← Finset.sum_coe_sort P.support]
    refine w112141 hM hτ w115381 hρ (hIn M hM hd₂ τ hτ L i y hy F ρ hρ) h₀ b φ hφ
      (fun α : P.support => ∏ c, T c ^ (α : w935068 g M →₀ ℕ) c) Finset.univ
      (fun α => P.coeff (α : w935068 g M →₀ ℕ)) (by simp) ?_
    have hT : ∀ᵐ z, ∀ c, w391317 i τ ρ ((T c : w508860 hM ρ) : F) z =
        w304546 M τ z c / w304546 M τ z b := by
      rw [ae_all_iff]
      intro c
      filter_upwards [w059980 hτ w115381 hρ (X c) (X b) (hX b)] with z h
      rw [w736504, h.2, eval₂_X, eval₂_X]
    have w728137 : ∀ᵐ z, ∀ α : P.support, w391317 i τ ρ
        (((∏ c, T c ^ (α : w935068 g M →₀ ℕ) c : w837537 hM ρ b) :
          w508860 hM ρ) : F) z =
        ∏ c, w391317 i τ ρ ((T c : w508860 hM ρ) : F) z ^
          (α : w935068 g M →₀ ℕ) c := by
      rw [ae_all_iff]
      intro α
      have w462571 : ∀ᵐ z, ∀ c, w391317 i τ ρ
          ((((T c : w508860 hM ρ)) ^ (α : w935068 g M →₀ ℕ) c :
            w508860 hM ρ) : F) z =
          w391317 i τ ρ ((T c : w508860 hM ρ) : F) z ^
            (α : w935068 g M →₀ ℕ) c :=
        ae_all_iff.mpr fun c => w613091 hτ w115381 hρ h₀ _ _
      filter_upwards [w209801 hτ w115381 hρ h₀ Finset.univ
        (fun c => (T c : w508860 hM ρ) ^ (α : w935068 g M →₀ ℕ) c), w462571]
        with z h₁ h₂
      have hc : ((∏ c, T c ^ (α : w935068 g M →₀ ℕ) c : w837537 hM ρ b) :
          w508860 hM ρ) =
          ∏ c, (T c : w508860 hM ρ) ^ (α : w935068 g M →₀ ℕ) c := by
        push_cast
        rfl
      rw [hc, h₁]
      exact Finset.prod_congr rfl fun c _ => h₂ c
    filter_upwards [hT, w728137] with z h₁ h₂
    have w579418 := w123930 hM hτ j₀ hP z (w304546 M τ z b)⁻¹
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort P.support] at w579418
    rw [← w579418]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [h₂ α]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [h₁ c, div_eq_mul_inv]
  have hp0 : (fun c => φ (T c)) ≠ 0 := fun h => by simpa [w789912] using congrFun h b
  obtain ⟨z, κ, _, hz⟩ := w144644 M hM hd₁ τ hτ _ hp0 hrel
  have hb : κ * w304546 M τ z b = 1 := by rw [← hz b, w789912]
  have w511358 : w304546 M τ z b ≠ 0 := right_ne_zero_of_mul_eq_one hb
  refine ⟨z, w511358, fun c => ?_⟩
  rw [hz c, eq_div_iff w511358, mul_right_comm, hb, one_mul]

end w439130.w611278
