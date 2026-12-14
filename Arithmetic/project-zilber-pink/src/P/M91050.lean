module
public import P.M97849
public import P.M45595
public import P.M17405
import P.M93060
import P.M56492

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)


theorem w844257 {k : ℕ} (D : w904492.v999155 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ w284486 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.w420401 T₀ ⊞₂ Z.w420401 w284486 = 0) (hF : ∀ v, Z.w420401 F₁ ⊞₂ Z.w420401 (F₂ v) = Z.w420401 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : w327685 y n) (hx : ∀ v, w327685 (x v) n) {δ : ℝ}
    (w590547 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.v565840.w625229 (w004295 OnePoint.infty) y n - D.v565840.v201174)
    (h₂ : ∀ v, α₂ ≤ D.v565840.w625229 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, w530770 (D.z w) w284486)
    (hr : w225675 (D.v565840.v892529 (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.v166931 D.v565840 (ι (u v) : OnePoint (w637941 P)) q ≤
      (hi / lo : ℝ) * Z.v166931 D.v565840 (ι (u v') : OnePoint (w637941 P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with w615772
  have w888618 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have w336326 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) w888618.le
  have w199864 : κ * lo = hi := by rw [w615772]; field_simp
  have hr0 : 0 ≤ r := le_trans (w903466.w603083 _) hr
  set w139685 : OnePoint (w637941 P) := (ι (u v') : OnePoint (w637941 P)) with hxv
  set p : w637941 P × w637941 P := w110438 (w004295 w139685) with w008784
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.w520393 D.v565840 p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have w691000 : w225675 H ≤ r := by
    have w451795 := Z.w426737 D.v565840 hp hp'
    have h1 : w225675 H ^ 2 = w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
      rw [w560912.w748461, w560912.w748461, hH, w451795]
    have ha := w903466.w603083 H
    have hb' := w903466.w603083 (D.v565840.v892529 (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (w637941 P)) := by
    simp [Finset.mem_image]
  have hI := Z.w500242 D.v565840 hy (Finset.univ.image fun v => (ι (u v) : OnePoint (w637941 P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), w903466.w044525] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = w004295 w139685 := by
    rw [show w004295 w139685 = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have w743437 := Z.w954458 D.v565840 hg hgx (hx v') hq
  rw [w903466.w044525, ← w008784, ← hH] at w743437
  have hpos := Z.w330547 D hp w284486
  rw [← hH] at hI hpos
  have w223934 := w903466.w828581 H (Z.w420401 T₀) (Z.w420401 w284486)
  rw [hT, w903466.w087532] at w223934
  have w547775 := w903466.w828581 H (Z.w420401 F₁) (Z.w420401 (F₂ v'))
  rw [hF v'] at w547775
  have hy1 : |w530770 H (Z.w420401 y) - w530770 H (Z.w420401 (hi • F₁))| ≤ w225675 H * dist (Z.w420401 y) (Z.w420401 (hi • F₁)) :=
    w903466.w366186 _ _ _
  have hx1 : |w530770 H (Z.w420401 (x v')) - w530770 H (Z.w420401 (lo • F₂ v'))| ≤
      w225675 H * dist (Z.w420401 (x v')) (Z.w420401 (lo • F₂ v')) := w903466.w366186 _ _ _
  have hdy : dist (Z.w420401 y) (Z.w420401 (hi • F₁)) ≤ δ := le_trans (Z.w429674 _ _) w590547
  have hdx : dist (Z.w420401 (x v')) (Z.w420401 (lo • F₂ v')) ≤ δ := le_trans (Z.w429674 _ _) (hxd v')
  rw [Z.w817772, w903466.w659468] at hy1
  rw [Z.w817772] at hdy
  rw [Z.w817772, w903466.w659468] at hx1
  rw [Z.w817772] at hdx
  have hny : w225675 H * dist (Z.w420401 y) (hi • Z.w420401 F₁) ≤ r * δ :=
    mul_le_mul w691000 hdy dist_nonneg hr0
  have hnx : w225675 H * dist (Z.w420401 (x v')) (lo • Z.w420401 (F₂ v')) ≤ r * δ :=
    mul_le_mul w691000 hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * w530770 H (Z.w420401 (F₂ v')) ≥ α₂ - Z.v166931 D.v565840 w139685 q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * w530770 H (Z.w420401 (F₂ v')) ≥ κ * (α₂ - Z.v166931 D.v565840 w139685 q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc w336326
    rw [← w199864]; nlinarith [this]
  have hbt : w530770 H (Z.w420401 T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * w530770 H (Z.w420401 F₁) ≤ (hi : ℝ) * (b - w530770 H (Z.w420401 (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, w743437, hy2, hny, hc', ha]

theorem w701345 {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (w663229 : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (w036682 : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨w356495, -, w159613⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f w356495 with hm
  have hm0 : 0 ≤ m := hf w356495
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => w159613 w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := w036682 w356495
  have w428159 : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have w725393 : o ≤ M := le_max_left _ _
  have w646646 : 0 ≤ M := le_max_right _ _
  have w030011 : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have w022361 : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right w022361 (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have w911673 : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem w282706 {k : ℕ} (D : w904492.v999155 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (w663229 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (w502249 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ w284486 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.w420401 T₀ ⊞₂ Z.w420401 w284486 = 0) (hF : ∀ v, Z.w420401 F₁ ⊞₂ Z.w420401 (F₂ v) = Z.w420401 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : w327685 y n) (hx : ∀ v, w327685 (x v) n) {δ : ℝ}
    (w590547 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.v565840.w625229 (w004295 OnePoint.infty) y n - D.v565840.v201174)
    (h₂ : ∀ v, α₂ ≤ D.v565840.w625229 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, w530770 (D.z w) w284486)
    (hr : w225675 (D.v565840.v892529 (0, 1)) ≤ r) (v : V) :
    Z.v166931 D.v565840 (ι (u v) : OnePoint (w637941 P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := w701345 (fun w => Z.v166931 D.v565840 (ι (u w) : OnePoint (w637941 P)) q)
    (fun w => Z.w914768 D.v565840 _ q) hθ w663229 w502249
    (Z.w844257 D hlo u hu F₂ hT hF hq x hy hx w590547 hxd h₁ h₂ hb hr)
  have w573381 : Z.v166931 D.v565840 (ι (u v) : OnePoint (w637941 P)) q ≤ ∑ w, Z.v166931 D.v565840 (ι (u w) : OnePoint (w637941 P)) q :=
    Finset.single_le_sum (f := fun w => Z.v166931 D.v565840 (ι (u w) : OnePoint (w637941 P)) q)
      (fun w _ => Z.w914768 D.v565840 _ q) (Finset.mem_univ v)
  have w646646 := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem w167312 {k : ℕ} (D : w904492.v999155 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (w663229 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (w502249 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ w284486 F₁ : M.F} (F₂ : V → M.F) (hT : Z.w420401 T₀ ⊞₂ Z.w420401 w284486 = 0)
    (hF : ∀ v, Z.w420401 F₁ ⊞₂ Z.w420401 (F₂ v) = Z.w420401 T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : w327685 y n) (hx : ∀ v, w327685 (x v) n) {δ : ℝ} (w590547 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.v565840.w625229 (w004295 OnePoint.infty) y n - D.v565840.v201174)
    (h₂ : ∀ v, α₂ ≤ D.v565840.w625229 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, w530770 (D.z w) w284486)
    (hr : w225675 (D.v565840.v892529 (0, 1)) ≤ r) :
    ∑ v, Z.v166931 D.v565840 (ι (u v) : OnePoint (w637941 P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact w701345 (fun w => Z.v166931 D.v565840 (ι (u w) : OnePoint (w637941 P)) q)
    (fun w => Z.w914768 D.v565840 _ q) hθ w663229 w502249
    (Z.w844257 D hlo u hu F₂ hT hF hq x hy hx w590547 hxd h₁ h₂ hb hr)

end w507421

end w883580.Field
