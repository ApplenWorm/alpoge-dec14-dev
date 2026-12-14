import P.M30414

noncomputable section

namespace w439130.w893729.Val.w633313

open w902588
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]

theorem w354641 (hC : w325526) (X : Frame k K) (f : K) (U : Finset (w877358 k K))
    (hU : ∀ P ∉ U, X.v163401 P f = 0) : ∑ P ∈ U, X.v163401 P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.w414093 k K X f
  have h1 : ∑ P ∈ U, X.v163401 P f = ∑ P ∈ U ∪ S, X.v163401 P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ w654338 => hU P w654338
  have h2 : ∑ P ∈ S, X.v163401 P f = ∑ P ∈ U ∪ S, X.v163401 P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ w572634 => hS0 P w572634
  rw [h1, ← h2, hS]

theorem w007175 (hC : w325526) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : w877358 k K) :
    P.v494659 (-(2 * X.K P)) η := by
  have h := (hC.w335429 k K _ η).mp hη P
  simpa using h

omit [w030724 k K] in
theorem w302632 {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def v288850 (c : k) : Set (w877358 k K) := {y | y.v494659 1 (X.x - algebraMap k K c)}

theorem w032015 (hC : w325526) (hO : w930170) (hb : v782116 X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : w877358 k K) (hP : ∀ i, P ∉ v288850 X (b i)) : X.v163401 P η = 0 := by
  obtain ⟨-, -, -, -, w472461⟩ := hO k K X s b hb
  apply hC.w921809 k K X P η
  have hg := w007175 hC X hη P
  by_cases h0 : P.v494659 0 X.x
  · have h1 := P.w424189 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((w472461 P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((w472461 P).1 h0).1
    rw [hK] at hg ⊢
    exact P.w826404 (by norm_num) hg

theorem w491335 (hC : w325526) (hO : w930170) (hb : v782116 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : w877358 k K) (hPc : P ∉ v288850 X c) (hP : ∀ i, P ∉ v288850 X (b i)) :
    X.v163401 P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨w592256, -, -, -, w472461⟩ := hO k K X s b hb
  have hx := w302632 w592256 c
  apply hC.w921809 k K X P
  have hg := w007175 hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.v494659 0 X.x
  · have h1 := P.w424189 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have w713276 : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((w472461 P).2 _ h1).2.2.2.1 hc
    have hz := ((w472461 P).2 _ h1).2.2.2.2 c w713276
    have hi := P.w981085 hC hx hz
    rw [hK] at hg ⊢
    have := P.w058150 hC.w633397 hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (w472461 P).1 h0
    have hi : P.v494659 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.w926864 hC.w633397 hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.w826404 (by norm_num) (P.w058150 hC.w633397 hg hi)

theorem w750087 (hC : w325526) (hO : w930170) (hb : v782116 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : w877358 k K) (hP : P ∈ v288850 X (b i)) :
    X.v163401 P (η / (X.x - algebraMap k K c)) = X.v163401 P η / (b i - c) := by
  obtain ⟨w592256, -, -, -, w472461⟩ := hO k K X s b hb
  have hx := w302632 w592256 c
  have hxd := w302632 w592256 (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with w799495
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have w105189 : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have w242439 : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [w799495, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.v494659 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (w472461 P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.v494659 0 g := by
    have := P.w058150 hC.w633397 (P.w981085 hC hx hz) (P.w133803 hC.w041664 (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.v494659 (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.v163401 P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.w921809 k K X P
    have := P.w058150 hC.w633397 (P.w058150 hC.w633397 (w007175 hC X hη P) hd) hg0
    exact P.w826404 (by omega) this
  have w081924 := (hC.w848692 k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have w239453 := (hC.w848692 k K X P η 0 (b i - c)⁻¹).2
  rw [heq, w081924, hreg, w239453, add_zero, div_eq_inv_mul]

theorem w840327 (hC : w325526) (hO : w930170) (hb : v782116 X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : w877358 k K) (hP : P ∈ v288850 X c) :
    X.v163401 P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨w592256, -, -, -, w472461⟩ := hO k K X s b hb
  have hx := w302632 w592256 c
  have hP' : P.v494659 1 (X.x - algebraMap k K c) := hP
  have hspec := (w472461 P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.v121985 (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have w112245 : P.v494659 (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := w007175 hC X hη P
    have hi : P.v494659 (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.w926864 hC.w633397 hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.w058150 hC.w633397 hg hi
    simpa using this
  rw [hC.w359461 k K X P _ _ hz w112245, hD, div_one, div_mul_cancel₀ _ hx]

end w439130.w893729.Val.w633313
