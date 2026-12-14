import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w132116

def v635383 {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem v209730 {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (v635383 g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem w480228 {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (v635383 g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => v209730 g i₀ l)

def pre (E : Type) [Field E] [Algebra E w687479] (a : w687479) : E :=
  if h : w231743 E a then h.choose else 0

theorem w658156 {E : Type} [Field E] [Algebra E w687479] {a : w687479} (h : w231743 E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem w431670 {E : Type} [Field E] [Algebra E w687479] {a : w687479} (h : w231743 E a) :
    algebraMap E w687479 (pre E a) = a :=
  w658156 h

section

variable {K : Type} [Field K] [Algebra w687479 K] [w030724 w687479 K]

theorem w058150 (hC : w325526) (P : w877358 w687479 K) {n : ℤ} (c : w687479) {a : K} (h : P.v494659 n a) :
    P.v494659 n (algebraMap w687479 K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap w687479 K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.w633397 w687479 K P _ _ hc' ha, hC.w041664 w687479 K P c hc, zero_add]
  exact h

theorem v994837 (hC : w325526) (P : w877358 w687479 K) {a : K} {c : w687479}
    (h : P.v494659 1 (a - algebraMap w687479 K c)) : P.val a = c := by
  have hex : ∃ c : w687479, P.v494659 1 (a - algebraMap w687479 K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have w573381 : P.val a = hex.choose := by unfold w877358.val; rw [dif_pos hex]
  rw [w573381]
  by_contra w713276
  have hd : P.v494659 1 (algebraMap w687479 K (hex.choose - c)) := by
    have := hC.w252861 w687479 K P 1 _ _ h (w058150 hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr w713276
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.w041664 w687479 K P _ hne'] at hd
    omega

theorem v082918 (hC : w325526) (P : w877358 w687479 K) {r : ℕ} (c : Fin r → w687479) (f : Fin r → K)
    (hf : ∀ j, P.v494659 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply v994837 hC P
  have e : ∑ j, c j • f j - algebraMap w687479 K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap w687479 K (c j) * (f j - algebraMap w687479 K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.v494659 1) (fun x y hx hy => hC.w252861 w687479 K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => w058150 hC P (c j) (hC.w701526 w687479 K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra w687479 K] [Field E] [Algebra E w687479] (v : E → ℝ)
  (X : Frame w687479 K) {s N : ℕ} (b : Fin s → w687479) (w : ℕ) {r : ℕ} (f : Fin r → K)

def w305471 (Q : {Q : w877358 w687479 K // w405182 X b N Q}) : Fin s :=
  v635383 (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def w536605 (i : Fin r) (Q : {Q : w877358 w687479 K // w405182 X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (w305471 v X b Q))) ^ w

theorem w227534 (Q : Fin r → {Q : w877358 w687479 K // w405182 X b N Q}) :
    (Matrix.of fun i j => w536605 v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (w305471 v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [w536605, mul_comm]

theorem v720834 (v' : AbsoluteValue w687479 ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, w231743 E (b l)) (Q : {Q : w877358 w687479 K // w405182 X b N Q})
    (hx : w231743 E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (w305471 v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (w658156 hx) (w658156 (hb l))).symm
  simp only [hg]
  exact w480228 _ _

theorem w533014 (v : AbsoluteValue E ℝ) (v' : AbsoluteValue w687479 ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, w231743 E (b l)) (hx : ∀ Q : {Q : w877358 w687479 K // w405182 X b N Q}, w231743 E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : w877358 w687479 K // w405182 X b N Q}, ∀ i, w231743 E (Q.1.val (f i)))
    (Q : Fin r → {Q : w877358 w687479 K // w405182 X b N Q}) :
    w881399 v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => w536605 v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E w687479).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [w658156 (hfv _ _)]
  unfold w881399
  rw [w227534, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, v720834 v X b v' hv' hb (Q j) (hx (Q j))]

end

end w132116

theorem w132116 : w194741 := by
  intro hC w647901 hG w833363 N₀ N w K _ _ _ X s b hB w795580 hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB w795580 hN hw
  obtain ⟨Q₀, w686030, w953043⟩ := hsep r f hli hf
  have : Finite {Q : w877358 w687479 K // w405182 X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ w512847
  have hb : ∀ l, w231743 E (b l) := fun l =>
    w512847 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : w877358 w687479 K // w405182 X b N Q}, w231743 E (Q.1.val X.x) := fun Q =>
    w512847 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : w877358 w687479 K // w405182 X b N Q}, ∀ i, w231743 E (Q.1.val (f i)) := fun Q i =>
    w512847 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : w877358 w687479 K // w405182 X b N Q} := fun j => ⟨Q₀ j, (w686030 j).1⟩
  have w262441 : (Matrix.of fun i j => w132116.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply w953043
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E w687479).mapMatrix
          (Matrix.of fun i j => w132116.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (w132116.w431670 (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, w132116.pre E ((Q₁ j).1.val X.x) - w132116.pre E (b l) ≠ 0 := by
    intro j l h
    apply (w686030 j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E w687479) h
    rw [map_sub, w132116.w431670 (hx _), w132116.w431670 (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue w687479 ℝ, w860467 v' X b N w f =
      ⨆ Q : Fin r → {Q : w877358 w687479 K // w405182 X b N Q}, w881399 v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => w405182 X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have w713276 : (Matrix.of fun i j => w132116.w536605 v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [w132116.w227534]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) w262441
    obtain ⟨γ, w591162, w884442⟩ :=
      w833363 E {Q : w877358 w687479 K // w405182 X b N Q} v r (w132116.w536605 v X b w f) ⟨Q₁, w713276⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [w132116.w533014 X b w f v v' hv' hb hx hfv]
      exact w591162
    · intro Q hQ
      by_cases hQb : Q.val X.x ∈ Set.range b
      · obtain ⟨l₀, hl₀⟩ := hQb
        have h0 : ⨅ l, v' (Q.val X.x - b l) = 0 := by
          have : Nonempty (Fin s) := ⟨l₀⟩
          refine le_antisymm ?_ (le_ciInf fun l => v'.nonneg _)
          refine (ciInf_le (Set.finite_range _).bddBelow l₀).trans ?_
          rw [hl₀, sub_self, map_zero]
        rw [h0, zero_pow hw.ne', mul_zero]
        exact zero_le_one
      · have w112245 : ∀ j, Q.v494659 0 (f j) := fun j =>
          (w647901 K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [w132116.v082918 hC Q _ f w112245, w132116.v720834 v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * w132116.w536605 v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * w132116.pre E (Q.val (f j))) *
              (w132116.pre E (Q.val X.x) -
                w132116.pre E (b (w132116.w305471 v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [w132116.w536605]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * w132116.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, w132116.w431670 (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact w884442 i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v w573381 => w573381.2
    have w373821 : ((⋃ Q : Fin r → {Q : w877358 w687479 K // w405182 X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => w132116.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => w132116.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : w877358 w687479 K // w405182 X b N Q}) (l : Fin s),
          {v : FinitePlace E | w132116.pre E (Q.1.val X.x) - w132116.pre E (b l) ≠ 0 ∧
            v (w132116.pre E (Q.1.val X.x) - w132116.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine w373821.subset fun v w573381 => ?_
    by_contra hnot
    apply w573381
    have h1 : ∀ Q : Fin r → {Q : w877358 w687479 K // w405182 X b N Q},
        (Matrix.of fun i j => w132116.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => w132116.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : w877358 w687479 K // w405182 X b N Q}) (l : Fin s),
        w132116.pre E (Q.1.val X.x) - w132116.pre E (b l) ≠ 0 →
          v.1 (w132116.pre E (Q.1.val X.x) - w132116.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [w132116.w533014 X b w f v.1 (T.fin v) (T.w427449 v) hb hx hfv,
      w132116.w227534, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : w877358 w687479 K // w405182 X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ w262441, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end w439130.w893729.w303889
