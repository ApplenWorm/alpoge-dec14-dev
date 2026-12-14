import P.M30414

noncomputable section

namespace w439130.w893729.Val.w977671

open Module w902588 IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w843935 (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = v809484 X b := by
  simp [v809484, map_prod]

variable [w030724 k K]

theorem w239438 (hC : w325526) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : w877358 k K) :
    y.v494659 (-(2 * X.K y)) η := by
  have h := (hC.w335429 k K _ η).mp hη y
  simpa [Frame.R] using h

theorem w888315 (hC : w325526) (y : w877358 k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.v494659 0 (f i)) : y.v494659 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.w133803 hC.w041664 (1 : k), by simpa using y.v511997 hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.w058150 hC.w633397 hj' ih1, ?_⟩
    rw [y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hj' ih1, ih2]

theorem w299411 (hC : w325526) (X : Frame k K) (y : w877358 k K) (hy : y.v494659 0 X.x) (a : k) :
    y.v494659 0 (X.x - algebraMap k K a) :=
  y.w305260 hC.w633397 hC.w252861 hy (y.w133803 hC.w041664 a)

theorem w727614 (hC : w325526) (hO : w930170) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : v782116 X b) {η : K} (hη : η ∈ X.R 2 0) (y : w877358 k K) (hy : y.v494659 0 X.x) :
    y.v494659 0 (η * v809484 X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.v494659 1 (X.x - algebraMap k K (y.val X.x)) := y.w424189 hC hy
  obtain ⟨-, -, hK, w845572, -⟩ := (hy' y).2 (y.val X.x) h1
  have w504720 := w239438 hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : v809484 X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.v494659 (y.v121985 (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have w220781 := (w888315 hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => w299411 hC X y hy (b j)).1
    have w450383 := y.w058150 hC.w633397 he w220781
    rw [← hsplit] at w450383
    have w029853 := y.w058150 hC.w633397 w450383 w450383
    rw [← pow_two] at w029853
    have w264725 := y.w058150 hC.w633397 w504720 w029853
    rw [hK, ← hi] at w264725
    exact y.w826404 (by omega) w264725
  · have hK0 := w845572 hc
    rw [hK0] at w504720
    have w450383 : y.v494659 0 (v809484 X b) := (w888315 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => w299411 hC X y hy (b j)).1
    have w029853 := y.w058150 hC.w633397 w450383 w450383
    rw [← pow_two] at w029853
    simpa using y.w058150 hC.w633397 w504720 w029853

theorem w371749 (hC : w325526) (hO : w930170) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : v782116 X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : w877358 k K)
    (hy : y.v494659 1 (X.x - algebraMap k K c)) :
    y.val (η * v809484 X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, w845572, -⟩ := (hy' y).2 c hy
  have w504720 := w239438 hC X hη y
  rw [w845572 hc] at w504720
  have w458178 : y.v494659 0 η := by simpa using w504720
  obtain ⟨hd, w672845⟩ : y.v494659 0 (v809484 X b) ∧ y.val (v809484 X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    w888315 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => w299411 hC X y hx (b j)
  have w458488 : y.val (v809484 X b) = ∏ j, (c - b j) := by
    rw [w672845]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.v701206 hC hx (y.w133803 hC.w041664 (b j)), hxv,
      y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
  rw [y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 w458178 (y.w433400 hC hd 2),
    y.v855644 hC hd, w458488]

theorem w573104 {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem w035903 {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (w348245 b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [w348245, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem v044035 (hC : w325526) (hO : w930170) (w246785 : w874252) (w433252 : w771053) (hRS : w269124)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : v782116 X b) {η : K} (hη : η ∈ X.R 2 0) :
    w101466 X (η * v809484 X b) ∧
      v159054 X (η * v809484 X b) = w348245 b (fun i => w398963 X (b i) η) ∧
      v159054 X (η * v809484 X b ^ 2) = w348245 b (fun i => w398963 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, v908891 X b u η = ∑ i, u i * w398963 X (b i) η := by
  have : IsAlgClosed k := w030724.w026728 (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => w398963 X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : w877358 k K, y.v494659 0 X.x → y.v494659 0 (η * v809484 X b ^ 2) :=
    w727614 hC hO X b hB hη
  have key : v159054 X (η * v809484 X b ^ 2) = w348245 b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (v159054 X (η * v809484 X b ^ 2)).eval c = (w348245 b r * P).eval c
    rw [w433252 k K X s b hB _ hreg c hc']
    have w596599 : (∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val (η * v809484 X b ^ 2)) =
        ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => w371749 hC hO X b hB hη hc' y hy
    rw [w596599]
    have hm : (∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), w573104 b r hc']
    simp [hP, w348245, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = v809484 X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, w843935]
  have w579870 : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have w043288 : w101466 X (η * v809484 X b ^ 2) := (w246785 k K X _ hreg).1
  have w674389 : Algebra.trace k⟮X.x⟯ K (η * v809484 X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * v809484 X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have w177318 : Algebra.trace k⟮X.x⟯ K (η * v809484 X b) = aeval (AdjoinSimple.gen k X.x) (w348245 b r) := by
    have h := w043288
    rw [w101466, key, map_mul, w674389] at h
    apply mul_left_cancel₀ w579870
    rw [← h, mul_comm]
  have w145434 : w101466 X (η * v809484 X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * v809484 X b)) ⟨w348245 b r, w177318.symm⟩
  have w280198 : v159054 X (η * v809484 X b) = w348245 b r := hinj (by rw [w145434, w177318])
  refine ⟨w145434, w280198, key, fun u => ?_⟩
  simp only [v908891, w280198]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [w035903, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end w439130.w893729.Val.w977671

namespace w439130.w893729.Val

theorem w177581 : w267156 := by
  intro hC hO w246785 w433252 hRS k K _ _ _ _ X s b hB η hη
  exact w977671.v044035 hC hO w246785 w433252 hRS X b hB hη

end w439130.w893729.Val
