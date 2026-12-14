module

public import P.M69642
public import P.M28661
public import P.M44989
public import P.M22145
public import P.M97536
public import P.M78089
public import P.M68111

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

section Elements
variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem w395484 {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.w530411 B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [v747052.Sub.w122697, v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.w509559] at hx
    rw [v747052.Sub.v205885, w015096, v834731]
    refine Submodule.add_mem _ (v747052.Sub.v501117.2 ⟨_, hx.1, rfl⟩) ?_
    exact (v747052.Sub.v186788.1 hB) hx.2
  · rw [v747052.Sub.w122697, v747052.Sub.v186788]
    intro a ha
    rw [v747052.Sub.v205885]
    refine v747052.Sub.v501117.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [v747052.Sub.w509559]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [w015096, v834731]
      ext k
      simp

theorem w193230 (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.w530411 B ⊓ v747052.Sub.v663963 (Matrix.fromCols G 1) ⊥ ⊓
        v747052.Sub.v663963 (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [v747052.Sub.v105341, v747052.Sub.v254729, Submodule.mem_inf, v747052.Sub.v205885, Submodule.mem_bot,
    w015096, v834731, w237600, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show v089970 A.M.W G 0 + 0 = 0
    simp

theorem w184484 {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.w530411 (S'.map G) ⊓ v747052.Sub.v663963 (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [v747052.Sub.v186788]
  intro a ha
  refine v747052.Sub.v501117.2 ⟨Sum.elim a (-(v089970 A.M.W G a)), ?_, ?_⟩
  · simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.w509559, v747052.Sub.v205885, v747052.Sub.v254729,
      Submodule.mem_bot, w015096, v834731]
    refine ⟨⟨(v747052.Sub.v186788.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (v747052.Sub.v501117.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [w015096, v834731, w237600]
    simp

end Elements

theorem w284324 {A : v746865} (d : v622112 A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.v968609 S) (hS' : A.v968609 S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (w469849 : w027489 (w837720 ℚ g) N) :
    d.deg S - d.deg S' - (w322504.w553964 S - w322504.w553964 S') * Real.log N -
        3 * w894435 (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (v746865.w373349 g S) - d.deg (v746865.w373349 g S') := by
  classical
  set G : Matrix κ ι ℚ := w837720 ℚ g with w281082
  set B : A.M.Sub κ := v746865.w373349 g S' with w332491
  set X : A.M.Sub (ι ⊕ κ) := v746865.w550236 S B with w836095
  have hB : A.v968609 B := v746865.w807091 _ hS'
  have hX : A.v968609 X := v746865.w999643 hS hB
  have w896707 : B ≤ S.map G := v747052.Sub.v146988 _ hle
  have w642740 : w322504.w553964 B = w322504.w553964 S' := w773256.w270266 hg S'
  have w660569 : w322504.w553964 (v746865.w373349 g S) = w322504.w553964 S := w773256.w270266 hg S
  have w595136 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.w387355 hS hB G (1 : Matrix κ κ ℚ) w595136
  set w975862 : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with w187204
  have hnorm : w027489 w975862 N := by
    intro k j
    cases j with
    | inl i => simpa [w187204] using w469849 k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [w187204]
      · simp [w187204, Matrix.one_apply_ne hk]
  have w877471 : X.map w975862 ≤ S.map G := by
    rw [v747052.Sub.w122697, v747052.Sub.v186788]
    intro x hx
    rw [w836095, v747052.Sub.w509559] at hx
    rw [v747052.Sub.v205885, w187204, w015096, w744018, v834731]
    refine Submodule.add_mem _ (v747052.Sub.v501117.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (v747052.Sub.v186788.1 w896707) hx.2
  have w107672 : w322504.w553964 (X.map w975862) ≤ w322504.w553964 S := (w322504.w168669 w877471).trans_eq w660569
  have bN := d.w843038 hX w128625 hnorm
  have w892533 := d.w638775 (X := X ⊓ v747052.Sub.v663963 w975862 ⊥)
    (v746865.w067405 hX (v746865.w258868 _ v746865.w870049))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with w038255
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have w371479 : w837720 ℚ t1 = Matrix.fromCols G 1 := by rw [w038255, w748890.w443614, w748890.v719688]
  have w172616 : w837720 ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, w748890.w443614, w748890.v719688, w748890.v450865]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ v747052.Sub.v663963 (Matrix.fromCols G 1) ⊥ with w423438
  have hK : A.v968609 K := v746865.w067405 hX (v746865.w258868 _ v746865.w870049)
  have v1 : d.w921249 X (Matrix.fromCols G 1) = d.w907786 X t1 := by rw [← w371479, d.w830389 hX]
  have v2 : d.w921249 K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.w907786 K pr := by
    rw [← w172616, d.w830389 hK]
  have w652704 : v746865.w373349 t1 X = v746865.w373349 g S := by
    show X.map (w837720 ℚ t1) = S.map G
    rw [w371479]; exact w395484 G w896707
  have w174800 : v746865.v569334 t1 X = K := by
    show X ⊓ v747052.Sub.v663963 (w837720 ℚ t1) ⊥ = K
    rw [w371479]
  have w148136 : v746865.v569334 pr K = ⊥ := by
    show K ⊓ v747052.Sub.v663963 (w837720 ℚ pr) ⊥ = ⊥
    rw [w172616]; exact w193230 S B G
  have w846827 : w322504.w553964 K = w322504.w553964 S' := by
    have h1 := w322504.w361357 (Matrix.fromCols G 1) X
    rw [w395484 G w896707] at h1
    have h2 : w322504.w553964 X = w322504.w553964 S + w322504.w553964 B := w322504.w008455 S B
    have h3 : w322504.w553964 (S.map G) = w322504.w553964 S := w660569
    rw [w423438]; linarith
  have w578182 : v746865.w373349 pr K = S' := by
    have hle' : S' ≤ v746865.w373349 pr K := by
      show S' ≤ K.map (w837720 ℚ pr)
      rw [w172616]; exact w184484 hle G
    have w337364 : w322504.w553964 (v746865.w373349 pr K) ≤ w322504.w553964 S' := by
      have h1 := w322504.w361357 (w837720 ℚ pr) K
      have h2 : K ⊓ v747052.Sub.v663963 (w837720 ℚ pr) ⊥ = ⊥ := w148136
      rw [h2, w322504.w629957] at h1
      show w322504.w553964 (K.map (w837720 ℚ pr)) ≤ w322504.w553964 S'
      linarith
    exact (w322504.w481802 hle' w337364).symm
  have w162185 : d.deg X = d.deg S + d.deg B := d.w530411 S B hS hB
  have hτ1 := w773256.w827549 t1 hX
  have hτ2 := w773256.w827549 pr hK
  have e1 : d.w907786 X t1 = d.deg S + d.deg B - d.deg K - d.deg (v746865.w373349 g S) + A.v918804 t1 X := by
    unfold v622112.w907786; rw [w174800, w652704, w162185]
  have e2 : d.w907786 K pr = d.deg K - d.deg S' + A.v918804 pr K := by
    unfold v622112.w907786; rw [w148136, w578182, w748890.w978364 d]; ring
  have w463900 : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [v747052.Sub.v117787, w642740, w463900, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have w971825 : w894435 (Fintype.card ι + Fintype.card κ) ≤ w894435 (Fintype.card ι + 2 * Fintype.card κ) :=
    w818903 (by omega)
  have w755687 : w894435 (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      w894435 (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [w755687] at bN
  have w587115 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have w454750 : w322504.w553964 (X.map w975862) * Real.log N ≤ w322504.w553964 S * Real.log N :=
    mul_le_mul_of_nonneg_right w107672 w587115
  nlinarith [hτ1, hτ2, bN, w892533, key, w971825, w454750]

end w883580
