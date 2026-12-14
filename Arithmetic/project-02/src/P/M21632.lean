import P.M30367
import P.M30466

noncomputable section
namespace w439130.w618655.w584360
open w902588 w497509
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)
include L

theorem w916034 {E E' : v211053 k K} (h : ∀ P, E P ≤ E' P) : w169090 k E ≤ w169090 k E' := by
  intro f hf
  rw [L.w335429 k K] at hf ⊢
  exact fun P => w826404 L (hf P) (by linarith [h P])

theorem v821385 {E E' : v211053 k K} (h : w169090 k E ≤ w169090 k E') :
    Module.finrank k (w169090 k E) ≤ Module.finrank k (w169090 k E') := by
  haveI := L.w581873 k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem w703938 : w169090 k (0 : v211053 k K) = Submodule.span k {1} := by
  ext f
  rw [L.w335429 k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.w596665 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using w133803 L P c

theorem w018049 : Module.finrank k (w169090 k (0 : v211053 k K)) = 1 := by
  rw [w703938 L]; exact finrank_span_singleton one_ne_zero

theorem w522354 : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : w030724 k K).w059386
  have w597550 : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.w348956 k K x w597550
  exact ⟨⟨x, D, hD⟩⟩

theorem w436605 (X : Frame k K) : Module.finrank k (X.R 1 0) = w236986 k K := by
  have h := L.w263489 k K X X.K
  rw [sub_self, w018049 L, L.w350606 k K X] at h
  show Module.finrank k (w169090 k ((1 : ℤ) • X.K + 0)) = w236986 k K
  rw [one_smul, add_zero]
  omega

theorem w723246 (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.w302471 k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨w838305, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem w066818 (P : w877358 k K) :
    ∃ f : K, w668302 k f ≤ w236986 k K + 1 ∧ ∀ Q : w877358 k K, Q.v494659 1 f ↔ Q = P := by
  obtain ⟨X⟩ := w522354 (k := k) (K := K) L
  let E : v211053 k K := Finsupp.single P ((w236986 k K : ℤ) + 1)
  have w795580 : E.v957260 = (w236986 k K : ℤ) + 1 := by
    simp only [E, v211053.v957260]; rw [Finsupp.sum_single_index rfl]
  have w181890 := L.w263489 k K X E
  rw [w795580] at w181890
  have hnot : ¬ w169090 k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := v821385 (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [w703938 (k := k) (K := K) L])
    rw [w018049 (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have w767044 : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.v121985 h := by
    intro Q hQ
    have := (L.w335429 k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 w767044
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have w937357 : P.v121985 h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.w596665 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [w172478 L]
    refine (w570098 L h (w236986 k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [w795580]; push_cast; exact le_refl _
  · rw [w262462 L (inv_ne_zero w767044), w926864 L w767044]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem w285137 (P : w877358 k K) : ∃ u : K, w668302 k u ≤ 2 * w236986 k K + 1 ∧ P.v121985 u = 1 := by
  haveI : Infinite (w877358 k K) := L.w807625 k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : v211053 k K := Finsupp.single Q (2 * (w236986 k K : ℤ) + 1)
  let E : v211053 k K := E' - Finsupp.single P 1
  have w203611 : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have w748464 : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have w237745 : E'.v957260 = 2 * (w236986 k K : ℤ) + 1 := by
    simp only [E', v211053.v957260]; rw [Finsupp.sum_single_index rfl]
  have w795580 : E.v957260 = 2 * (w236986 k K : ℤ) := by
    simp only [E, v211053.v957260]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.w905596 k K E P (by rw [w795580])
  have hnot : ¬ w169090 k E ≤ w169090 k (E - Finsupp.single P 1) := by
    intro hle; have := v821385 L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.v121985 u := by
    rcases (L.w335429 k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [w203611] at h; omega
  have h2 : P.v121985 u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.w335429 k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, w203611]; omega
    · have := (L.w335429 k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (w570098 L u _).mpr ⟨E', ?_, ?_, w916034 L w748464 hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [w237745]; push_cast; exact le_refl _

theorem w037526 (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : w877358 k K, ∃ u : K, P.v121985 u = 1 ∧ P.v494659 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : w877358 k K) (u : K), P.v121985 u = 1 →
      (P.v494659 (-((w : ℤ) * X.K P)) φ ↔ P.v494659 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨w015127, w575570⟩ := L.w348956 k K u (w682435 L hu)
    have hsplit : X.D X.x = X.D u * w015127 X.x := by
      have h := L.w302471 k K w015127 X.D u w575570
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have w713276 : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.w381394 k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [w877358.v494659]
    rw [w262462 L h0, w262462 L (div_ne_zero h0 (pow_ne_zero _ w713276)),
      w620740 L h0 (pow_ne_zero _ w713276), v182947 L w713276, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ w169090 k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.w335429 k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.w477299 k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end w439130.w618655.w584360
