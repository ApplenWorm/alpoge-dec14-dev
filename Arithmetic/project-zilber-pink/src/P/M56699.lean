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
  refine ⟨fun h a => h (fun b => v747052.w816899 fun i => (x i).step b) (fun _ _ => v747052.w383104) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (v747052.Sub.ext fun w => v747052.w383104.trans (hA b w).symm)
theorem w317132.v633342 {x : ∀ i, (M i).F} {y y' : M'.F} (h : w317132 U x y) (h' : w317132 U x y') : y = y' :=
  w560912.ext (funext fun a => (w465836.1 h a).trans (w465836.1 h' a).symm)
theorem w147929 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).v804745 R) : w307669 𝒰 x :=
  w560912.w307669.v415705 R (.of_forall fun i => (h i).w630759)
theorem w815501 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, w307669 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).v311397 A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (w560912.w296011 _ (Finset.le_sup hj)).trans (by linarith)
theorem w307669.v908891 {x y : ∀ i, (M i).F} (hx : w307669 𝒰 x) (hy : w307669 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε ∧ dist (y i) ((y i).v311397 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (w560912.w296011 _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (w560912.w296011 _ (le_max_right A B)).trans (by linarith [hi.2])
theorem w307669.w847700 (hC : ∀ i, (M i).v296260 ≤ C) {x : ∀ i, (M i).F} (hx : w307669 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), w225675 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : w357961.v296260 ((M i).Sub Unit) ≤ max C 0 := by
    rw [w322504.w414012, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((w560912.w750666 (x i) A).w592254 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).v311397 A) + dist ((x i).v311397 A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold w225675 at h₁; linarith)
private theorem w113573 (hC : ∀ i, (M i).v296260 ≤ C) {x : ∀ i, (M i).F} (hx : w307669 𝒰 x) {y : M'.F}
    (h : w317132 U x y) : y = (U.w079450 hC).v054060 x :=
  w560912.ext (funext fun a => (w465836.1 h a).trans ((U.w079450 hC).w269943 hx a).symm)
theorem w307669.w415851 (U : w322504.v821677 𝒰 M M') (hC : ∀ i, (M i).v296260 ≤ C) {x : ∀ i, (M i).F} (hx : w307669 𝒰 x) :
    ∃ y, w317132 U x y :=
  ⟨(U.w079450 hC).v054060 x, w465836.2 fun a => (U.w079450 hC).w269943 hx a⟩
theorem w317132.w826453 (hC : ∀ i, (M i).v296260 ≤ C) {x x' : ∀ i, (M i).F} (hx : w307669 𝒰 x) (hx' : w307669 𝒰 x')
    {y y' : M'.F} (h : w317132 U x y) (h' : w317132 U x' y') :
    Tendsto (fun i => w530770 (x i) (x' i)) 𝒰 (𝓝 (w530770 y y')) := by
  rw [w113573 hC hx h, w113573 hC hx' h']
  exact (U.w079450 hC).w826453 hx hx'
theorem w317132.v591684 (hC : ∀ i, (M i).v296260 ≤ C) {x x' : ∀ i, (M i).F} (hx : w307669 𝒰 x) (hx' : w307669 𝒰 x')
    {y y' : M'.F} (h : w317132 U x y) (h' : w317132 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [w113573 hC hx h, w113573 hC hx' h']
  exact le_of_tendsto ((U.w079450 hC).w844922 hx hx') hε
theorem w317132.smul {x : ∀ i, (M i).F} {y : M'.F} (h : w317132 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    w317132 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine w465836.2 fun a => ?_
  rw [w560912.w927538 hc, w465836.1 h]
  simp only [w560912.w927538 hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.v500975 fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.v500975 fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem w079373 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.v500975 fun i => (x i).step a) = y.step a) :
    w317132 U x y :=
  w465836.2 fun a => by simp only [h]; exact y.left a
theorem w317132.w794308 {x : ∀ i, (M i).F} {y : M'.F} (h : w317132 U x y) {R : ℕ} (hx : ∀ i, w327685 (x i) R) (a : ℝ) :
    (U.v500975 fun i => (x i).step a) = y.step a := by
  rw [w465836.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.w566827 fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.v500975 fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.v500975 (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem w317132.w155751 {x : ∀ i, (M i).F} {y : M'.F} (h : w317132 U x y) {R : ℕ} (hx : ∀ i, w327685 (x i) R) :
    w327685 y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.w794308 hx]
  · exact congrArg U.v500975 (funext fun i => (hx i).1 a)
  · exact (congrArg U.v500975 (funext fun i => (hx i).2.1)).trans U.w263658
  · exact (congrArg U.v500975 (funext fun i => (hx i).2.2)).trans U.w971601
private theorem w567093 [Infinite K] {N : w322504.{0} K} {k : ℕ} (E : v999155 N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.v565840.v892529 p).step a = (E.w977455 (E.v498322 a) (E.v498322 a)).map (w781849 p _) := by
  rw [w569116.v892529, w023178.w120855]
  exact E.w515711 _ hp
section w731238
variable {k : ℕ} {D : ∀ i, v999155 (M i) k} {D' : v999155 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.v500975 fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem w578253 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.v500975 fun i => w264436 fun j => A j i) = w264436 fun j => U.v500975 (A j) := by
  simp only [w264436]
  rw [U.w428129]
  exact iInf_congr fun j => U.w239347 _ _
include hg hR hz
theorem w469525 (e : ℕ) : (U.v500975 fun i => (D i).w915440 e) = D'.w915440 e := by
  simp only [v999155.w915440, hg, hR]
  rw [U.w428129]
  refine iInf_congr fun v => ?_
  rw [U.w170083, w578253]
  exact congrArg _ (congrArg w264436 (funext fun j => hz v _))
theorem w338141 (e e' : ℕ) : (U.v500975 fun i => (D i).w643321 e e') = D'.w643321 e e' := by
  simp only [v999155.w643321]
  rw [U.w475450]
  exact iSup_congr fun j => by rw [U.w170083, w469525 hg hR hz]
theorem w576172 (e e' : ℕ) : (U.v500975 fun i => (D i).w977455 e e') = D'.w977455 e e' := by
  have w181890 : ∀ i, (D i).w492462 = D'.w492462 := fun i => by simp only [v999155.w492462, hR]
  have hl : ∀ i, (D i).w524508 = D'.w524508 := fun i => by simp only [v999155.w524508, hg, hR]
  have h : ∀ i, (D i).w977455 e e' = ((D i).w643321 (min e (2 * D'.w492462 + 1)) (e' + 2 * D'.w492462)).v663963
      (w165934 D'.w524508 e' (e' + 2 * D'.w492462)) := fun i => by simp only [v999155.w977455]; rw [hl i, w181890 i]
  rw [funext h, U.w239347, w338141 hg hR hz]; rfl
theorem w475791 [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.v500975 fun i => ((D i).v565840.v892529 p).step a) = (D'.v565840.v892529 p).step a := by
  have hidx : ∀ i, (D i).v498322 a = D'.v498322 a := fun i => by simp only [v999155.v498322, v999155.w492462, hR]
  have h : ∀ i, ((D i).v565840.v892529 p).step a = ((D i).w977455 (D'.v498322 a) (D'.v498322 a)).map (w781849 p _) :=
    fun i => by rw [w567093 _ hp, hidx]
  rw [funext h, U.w170083, w576172 hg hR hz, w567093 _ hp]
end w731238
end w357961.w904492
