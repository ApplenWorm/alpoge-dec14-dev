module

public import P.M66984
public import P.M90736
public import P.M81629

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w904492
open w903466
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {M' : w322504.{0} K}
  {U : w322504.v821677 𝒰 M M'} {C : ℝ}

theorem w465836 {x : ∀ i, (M i).F} {y : M'.F} :
    w317132 U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.v500975 fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => v747052.w152699 fun i => (x i).step b) fun _ _ => v747052.w184816, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => v747052.w152699 (M := fun i => (M i).tov747052) fun i => (x i).step b :=
    funext fun b => v747052.Sub.ext fun w => (hA b w).trans v747052.w184816.symm
  exact h a

theorem w317132.v633342 {x : ∀ i, (M i).F} {y y' : M'.F} (h : w317132 U x y) (h' : w317132 U x y') : y = y' :=
  w560912.ext (funext fun a => (w465836.1 h a).trans (w465836.1 h' a).symm)

theorem w147929 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).v804745 R) : w307669 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).w630759, dist_self]; exact hε.le⟩

theorem w815501 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, w307669 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).v311397 A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [w560912.w296011 (x j i) (Finset.le_sup (f := A) hj)]

theorem w307669.v908891 {x y : ∀ i, (M i).F} (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε ∧ dist (y i) ((y i).v311397 A) ≤ ε := by
  obtain ⟨A, hA⟩ := w815501 Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem w307669.w847700 (hC : ∀ i, (M i).v296260 ≤ C) {x : ∀ i, (M i).F} (hx : w307669 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), w225675 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).v311397 A) _).trans (add_le_add hi ?_)⟩
  exact ((w560912.w750666 (x i) A).w592254 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem w307669.w415851 (U : w322504.v821677 𝒰 M M') (hC : ∀ i, (M i).v296260 ≤ C) {x : ∀ i, (M i).F} (hx : w307669 𝒰 x) :
    ∃ y, w317132 U x y := by
  obtain ⟨lim, h⟩ := (U.w079450 hC).w501296 C hC
  exact ⟨lim x, w465836.2 (h x x (hx.v908891 hx)).2.2⟩

theorem w317132.w826453 (hC : ∀ i, (M i).v296260 ≤ C) {x x' : ∀ i, (M i).F} (hx : w307669 𝒰 x) (hx' : w307669 𝒰 x')
    {y y' : M'.F} (h : w317132 U x y) (h' : w317132 U x' y') :
    Tendsto (fun i => w530770 (x i) (x' i)) 𝒰 (𝓝 (w530770 y y')) := by
  obtain ⟨lim, hlim⟩ := (U.w079450 hC).w501296 C hC
  rw [h.v633342 (w465836.2 (hlim x x (hx.v908891 hx)).2.2), h'.v633342 (w465836.2 (hlim x' x' (hx'.v908891 hx')).2.2),
    (hlim x x' (hx.v908891 hx')).1]
  obtain ⟨B, hB⟩ := hx.w847700 hC
  obtain ⟨B', hB'⟩ := hx'.w847700 hC
  refine w329950 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (w248048 _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (w603083 _) ((w603083 _).trans hi.1)

theorem w317132.v591684 (hC : ∀ i, (M i).v296260 ≤ C) {x x' : ∀ i, (M i).F} (hx : w307669 𝒰 x) (hx' : w307669 𝒰 x')
    {y y' : M'.F} (h : w317132 U x y) (h' : w317132 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.w826453 hC hx hx h).add (h'.w826453 hC hx' hx' h')).sub
    ((h.w826453 hC hx hx' h').const_mul 2)).sqrt
  simp only [w206583, ← v758105, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem w317132.smul {x : ∀ i, (M i).F} {y : M'.F} (h : w317132 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    w317132 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine w465836.2 fun a => ?_
  simp only [w560912.w927538 hc]
  rw [w465836.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem w079373 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.v500975 fun i => (x i).step a) = y.step a) :
    w317132 U x y := w465836.2 fun a => by simpa only [h] using y.left a

theorem w317132.w794308 {x : ∀ i, (M i).F} {y : M'.F} (h : w317132 U x y) {R : ℕ} (hx : ∀ i, w327685 (x i) R) (a : ℝ) :
    (U.v500975 fun i => (x i).step a) = y.step a := by
  rw [w465836.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.w566827 fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.w566827 fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem w317132.w155751 {x : ∀ i, (M i).F} {y : M'.F} (h : w317132 U x y) {R : ℕ} (hx : ∀ i, w327685 (x i) R) :
    w327685 y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.w794308 hx, ← h.w794308 hx]
    exact congrArg U.v500975 (funext fun i => (hx i).1 a)
  · rw [← h.w794308 hx, ← U.w263658]
    exact congrArg U.v500975 (funext fun i => (hx i).2.1)
  · rw [← h.w794308 hx, ← U.w971601]
    exact congrArg U.v500975 (funext fun i => (hx i).2.2)

section w731238
variable {k : ℕ} {D : ∀ i, v999155 (M i) k} {D' : v999155 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.v500975 fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem w578253 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.v500975 fun i => w264436 fun j => A j i) = w264436 fun j => U.v500975 (A j) := by
  simp only [w264436, U.w428129]
  exact iInf_congr fun j => U.w239347 _ (A j)

include hg hR hz
theorem w469525 (e : ℕ) : (U.v500975 fun i => (D i).w915440 e) = D'.w915440 e := by
  simp only [v999155.w915440, hg, hR, U.w428129, U.w170083, w578253, hz]
theorem w338141 (e e' : ℕ) : (U.v500975 fun i => (D i).w643321 e e') = D'.w643321 e e' := by
  simp only [v999155.w643321, U.w475450, U.w170083, w469525 hg hR hz]
theorem w576172 (e e' : ℕ) : (U.v500975 fun i => (D i).w977455 e e') = D'.w977455 e e' := by
  have key : ∀ i, (D i).w977455 e e' = ((D i).w643321 (min e (2 * D'.w492462 + 1)) (e' + 2 * D'.w492462)).v663963
      (w165934 D'.w524508 e' (e' + 2 * D'.w492462)) := fun i => by
    have h₁ : (D i).w492462 = D'.w492462 := by rw [v999155.w492462, hR, v999155.w492462]
    have h₂ : (D i).w524508 = D'.w524508 := by rw [v999155.w524508, hg, hR, v999155.w524508]
    rw [v999155.w977455, h₂, h₁]
  simp only [key, U.w239347, w338141 hg hR hz]
  rfl
theorem w475791 [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.v500975 fun i => ((D i).v565840.v892529 p).step a) = (D'.v565840.v892529 p).step a := by
  have idx : ∀ i, (D i).v498322 a = D'.v498322 a := fun i => by rw [v999155.v498322, v999155.w492462, hR, v999155.v498322, v999155.w492462]
  simp only [v999155.w567093, idx, v999155.w515711 _ _ hp, U.w170083, w576172 hg hR hz]
end w731238

end w357961.w904492
