import P.M05259
import P.M28784

noncomputable section

open Set Metric

namespace w439130.w705092.Cone
open v746865
open w772194 (v506607 w142498 w685947)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma w557432 (φ : w703009 R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [w703009.val, h]

private lemma v939105 (φ : w703009 R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [w557432 φ hs, w557432 φ ht, w557432 φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  rw [w557432 φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma v767216 (φ : w703009 R) : φ.val (0 : K) = 0 := by
  rw [w557432 φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma v855644 (φ : w703009 R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [v511997]
  | succ e ih => rw [pow_succ, v939105 φ (pow_mem hs e) hs, ih, pow_succ]

private lemma w427006 (φ : w703009 R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [v511997]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, v939105 φ (h j) (prod_mem fun i _ => h i), ih]

private lemma w842243 (φ : w703009 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← v939105 φ hs hs', mul_inv_cancel₀ h0, v511997]

private lemma v422543 (φ : w703009 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (w842243 φ hs hs' h0)

private lemma v122144 (φ : w703009 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [v767216]
  · exact (inv_eq_of_mul_eq_one_right (w842243 φ hs hs' h0)).symm

private lemma v959279 (s : K) : Continuous fun φ : w703009 R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : w703009 R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w538035 {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : w703009 R => w142498 (φ.v821038 w) :=
  continuous_finsetSum _ fun i _ => ((v959279 (w i)).norm.pow 2)

private lemma w291016 (φ : w703009 R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < w142498 (φ.v821038 w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (v422543 φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma w649055 {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : w703009 R => Real.log (w142498 (φ.v821038 w)) :=
  (w538035 w).log fun φ => (w291016 φ hw).ne'

private lemma w610465 {n : ℕ} {U : w166840 (w703009 R) n} (w245098 : ∀ s ∈ R, U.w418478 (w703009.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.w026923 fun φ => Real.log (w142498 (φ.v821038 w)) :=
  ⟨r, fun j => w703009.val (w j), fun j => w245098 _ (hw j), fun x _ => ⟨w291016 x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma w172366 {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma w693757 {T : v930162 X n} {φ : X → ℝ} {l l' : v506607 n → ℂ} (h : T.v472058 φ l)
    (h' : ∃ C, ∀ ζ ∈ T.v202846, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.v472058 φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma w125747 {T : v930162 X n} {φ : X → ℝ} {l l' : v506607 n → ℂ} (h : T.v472058 φ l)
    (h' : EqOn l l' T.v202846) : T.v472058 φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma w196144 [TopologicalSpace X] {U : w166840 X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : v420879 k y n)

omit [Algebra k ℂ] in
private lemma w611410 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.w667821 b).2.mem i).1

omit [Algebra k ℂ] in
private lemma w077337 (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.w667821 b).2.mem i).2

omit [Algebra k ℂ] in
private lemma w624591 (hA : A.w077896 R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma w643224 (hA : A.w077896 R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := w624591 A hA b (w611410 A b i)

omit [Algebra k ℂ] in
private lemma w752418 (hA : A.w077896 R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : w166840 (w703009 R) n} {b : Fin A.N} {T : v930162 (w703009 R) n}

private lemma w504110 (hT : A.w374000 b T) (w408410 : T.w892331 U) {ζ : v506607 n} (hζ : ζ ∈ T.v202846) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := w408410.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma w248152 (hA : A.w077896 R) (hT : A.w374000 b T) (w408410 : T.w892331 U) {ζ : v506607 n} (hζ : ζ ∈ T.v202846)
    (e : Fin n → ℕ) : (T.ι ζ).val (v516291 e (A.z b)) = v516291 e ζ := by
  unfold v516291
  rw [w427006 _ _ _ (w643224 A hA b)]
  exact Finset.prod_congr rfl fun i _ => w504110 A hT w408410 hζ i

private lemma w367994 (hA : A.w077896 R) (hT : A.w374000 b T) (w408410 : T.w892331 U) {ζ : v506607 n} (hζ : ζ ∈ T.v202846)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [w427006 _ _ _ fun i => pow_mem (w643224 A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [v855644 _ (w643224 A hA b i), w504110 A hT w408410 hζ i]

private lemma w350289 (hT : A.w374000 b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.v202846, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((v959279 u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((v959279 u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have w728137 : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← v939105 (Φ ζ) hu hu', h, v511997]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one w728137
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one w728137
  refine ⟨hx, ?_⟩
  have w755455 : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have w167360 : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, w728137, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 w755455).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 w167360).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem w685979 : w068334 := by
  intro G w459411 w560959 k K _ _ _ _ n c P A a l R U w604799 w066773 w463900 hlead w318535 hR w688553 hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.w150829 k K n 0 c ![0, 1] A R U hy rfl (by simp) w066773 w318535 w688553
  obtain ⟨w651147, w737373⟩ := G.w719954 k K n 0 c ![0, 1] A R U hy rfl (by simp) w066773 w318535 w688553
  have hat := w737373 N b T hcov hdisc
  obtain ⟨w812574, w959680⟩ := w560959 k K n c A R U w066773 w318535 w688553
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := w066773.1 ⊤ fun _ => ValuationSubring.mem_top _
  have w713276 : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((w604799 b₀).1 i).1⟩
  have w559697 : ∀ i, U.w026923 (P.v456095 i) := fun i => w610465 w688553.w998366 (hw i) (w713276 i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have w636405 : (P.w641148 : w703009 R → ℝ) =
      fun φ => Real.log (w142498 (φ.v821038 (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [v056680.w641148, w142498, w703009.v821038, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, v511997, norm_one,
      one_pow]
  have w643497 : U.w026923 P.w641148 := by
    rw [w636405]
    exact w610465 w688553.w998366 hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have w510444 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have w807998 : ∀ b, Cone.w569275 A a b ∈ R ∧ (Cone.w569275 A a b)⁻¹ ∈ R := fun b => by
    have w573381 := (w318535.2.2 b).2.1
    have w731994 := (w318535.2.2 b).2.2.1
    have hwl : v516291 (a b) (A.z b) ∈ R := by
      unfold v516291
      exact prod_mem fun i _ => w643224 A w318535 b i
    have w642751 : (v516291 (a b) (A.z b))⁻¹ ∈ R := by
      unfold v516291
      exact w172366 _ _ fun i => w752418 A w318535 b i
    simp only [Cone.w569275, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem w573381 w642751, mul_mem w731994 hwl⟩
  obtain ⟨w926063, w748487⟩ := w812574 ω hlead w510444
  obtain ⟨w809230, w465785⟩ := w812574 _ w463900 w807998
  have w408410 : ∀ γ, (T γ).w892331 U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (w703009.val s ∘ (T γ).ι) (T γ).v202846 :=
    fun γ => (w959680 (b γ) (T γ) (hdisc γ) (w408410 γ)).1
  have w887369 : ∀ γ (i : Fin 5), (T γ).v472058 (P.v456095 i) (w703009.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (w959680 (b γ) (T γ) (hdisc γ) (w408410 γ)).2 _ (P.w i) _ ((w604799 (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((w604799 (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((w604799 (b γ)).1 i).1]; exact one_mem _, ((w604799 (b γ)).1 i).1⟩
  have w333448 : ∀ γ, (T γ).v472058 (P.v456095 0 - P.v456095 1) (w703009.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have w254759 := (w459411 n (w703009 R) U (P.v456095 0) (P.v456095 1)).1 (T γ) _ _ (-1) (w887369 γ 0) (w887369 γ 1)
    have he : (P.v456095 0 - P.v456095 1 : w703009 R → ℝ) = P.v456095 0 + ((-1 : ℤ) : ℝ) • P.v456095 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine w125747 w254759 fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, v939105 _ (hw _ _) (hwi _ _), v122144 _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).v472058 (v847804 A U c (Cone.w569275 A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a (b γ)) ζ := fun γ => by
    refine w125747 (w465785 (b γ) (T γ) (hdisc γ) (w408410 γ)) fun ζ hζ => ?_
    have w291618 := (w408410 γ).2.2.2.2 ζ hζ
    have w573381 := (w318535.2.2 (b γ)).2.1
    have hwl : v516291 (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold v516291
      exact prod_mem fun i _ => w643224 A w318535 (b γ) i
    have w642751 : (v516291 (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold v516291
      exact w172366 _ _ fun i => w752418 A w318535 (b γ) i
    simp only [Function.comp_apply, Cone.w569275]
    rw [((hdisc γ).1 _ w291618.1).2, div_eq_mul_inv, v939105 _ w573381 w642751, v122144 _ hwl w642751,
      w248152 A w318535 (hdisc γ) (w408410 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).v472058 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := w604799 (b γ)
    have h23 := (w459411 n (w703009 R) U (P.v456095 2) (P.v456095 3)).1 (T γ) _ _ (-1) (w887369 γ 2) (w887369 γ 3)
    have he : (P.θ : w703009 R → ℝ) = P.v456095 2 + ((-1 : ℤ) : ℝ) • P.v456095 3 := by
      funext φ
      simp [v056680.θ, sub_eq_add_neg]
    rw [he]
    refine w693757 h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (w077337 A (b γ) i)
    have w190203 : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := w350289 A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 w190203)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', w839582⟩ := hC ζ hζ
    have w718960 : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (w643224 A w318535 (b γ) i) _
    have hmono := w367994 A w318535 (hdisc γ) (w408410 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine v422543 _ w718960 ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (w752418 A w318535 (b γ) i) _
    have w107972 : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, v939105 _ w718960 (mul_mem (hw _ _) (hwi _ _)),
        v939105 _ (hw _ _) (hwi _ _), v122144 _ (hw _ _) (hwi _ _), hmono]
    have hl : (w703009.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (w703009.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [w107972, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact w839582
  have hα : Continuous U.α := by
    have he : (U.α : w703009 R → ℝ) = fun φ => Real.log (1 + w142498 (φ.v821038 A.v932159)) := by
      funext φ
      simp only [w166840.α, w688553.proj]
    rw [he]
    exact (continuous_const.add (w538035 _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (w584610 _)).ne'
  have w492148 : Continuous (v847804 A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (w318535.1 _) c) (w510444 b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (w318535.2.2 b₀).1 c) (w510444 b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (w649055 hs).sub (continuous_const.mul hα)
  have w745398 : Continuous (P.v456095 0 - P.v456095 1 : w703009 R → ℝ) :=
    (w649055 (w713276 0)).sub (w649055 (w713276 1))
  have w399561 : U.Le (v847804 A U c ω) (P.v456095 0 - P.v456095 1) :=
    (w459411 n (w703009 R) U _ _).2.2.1 N T w688553.w023062 hcov w492148.continuousOn w745398.continuousOn
      fun γ => ⟨_, w748487 (b γ) (T γ) (hdisc γ) (w408410 γ), w333448 γ⟩
  have w400025 : U.Le (P.v456095 0 - P.v456095 1) (v847804 A U c ω) :=
    (w459411 n (w703009 R) U _ _).2.2.1 N T w688553.w023062 hcov w745398.continuousOn w492148.continuousOn
      fun γ => ⟨_, w333448 γ, w748487 (b γ) (T γ) (hdisc γ) (w408410 γ)⟩
  have w557488 : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • v847804 A U c ω) = v847804 A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, w685947 k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := w066773.1 O hO
    have F := w604799 β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (w611410 A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (w077337 A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have w965683 : U.Le 0 P.θ := by
    choose B hB using fun j => w688553.w483221 (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := w291016 φ (w713276 2)
    have h3 := w291016 φ (w713276 3)
    have hle : w142498 (φ.v821038 (P.w 3)) ≤ (∑ j, B j) * w142498 (φ.v821038 (P.w 2)) :=
      calc w142498 (φ.v821038 (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * w142498 (φ.v821038 (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * w142498 (φ.v821038 (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have w463900 : Real.log (w142498 (φ.v821038 (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (w142498 (φ.v821038 (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, v056680.θ, Pi.sub_apply, v056680.v456095]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have w415459 : ∀ γ, (T γ).v137734 P.w641148 := fun γ => by
    rw [w636405]
    have hx := (w604799 (b γ)).1 4
    have hd := (w959680 (b γ) (T γ) (hdisc γ) (w408410 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (w604799 (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨w559697, w643497, N, b, T, A.v668546 U c, (P.m : ℝ)⁻¹ • v847804 A U c ω, fun γ => w703009.val (A.σ (b γ)),
    A.a ∘ b, w651147, hat, w196144 w399561 (by positivity), w196144 w400025 (by positivity), w965683, by rw [w557488]; exact w926063,
    w809230, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (w318535.1 _), hat.w354158 γ⟩, ?_,
      ⟨_, hdiff γ _ (w807998 _).1, w465785 (b γ) (T γ) (hdisc γ) (w408410 γ)⟩, w415459 γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), w887369 γ i⟩⟩⟩
  rw [w557488]
  exact ⟨_, hdiff γ _ (w510444 _).1, w748487 (b γ) (T γ) (hdisc γ) (w408410 γ)⟩

end w439130.w705092.Cone
