module

public import P.M98076

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

section w738162
open Polynomial
variable {K : Type} [Field K]

theorem w620242 {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem w555958 (a : K) : w004295 (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem w782012 (a : K) (e : ℕ) (i j : Fin e) :
    w741098 (w004295 (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [w555958]
  simp [w741098, w881701, sub_eq_add_neg]

theorem w789918 (a : K) (e : ℕ) :
    w741098 (w004295 (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * w741098 (w004295 (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [w782012]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [w782012]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Fin.coe_castSucc, if_true, mul_one]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc ((X - C a) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
              simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ) (Polynomial.natDegree_X_sub_C_le a)
          _ < i := by omega
      · intro k _
        have : (i : ℕ) ≠ k := by omega
        simp [this]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
    simp [this]
  · simp

theorem w093622 (s : OnePoint K) (e : ℕ) : IsUnit (w741098 (w004295 s) e).det :=
  isUnit_iff_ne_zero.2 (w879700 (by rw [w554659]; exact one_ne_zero) e)

theorem w274560 (a : K) (q e : ℕ) :
    w194193 (w004295 (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = w194193 (w004295 (a : OnePoint K)) q e := by
  have h1 := w093622 (a : OnePoint K) (e + 1)
  have h0 := w093622 (a : OnePoint K) e
  have key : (w741098 (w004295 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (w741098 (w004295 (a : OnePoint K)) e)⁻¹ := by
    calc (w741098 (w004295 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (w741098 (w004295 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (w741098 (w004295 (a : OnePoint K)) e * (w741098 (w004295 (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (w741098 (w004295 (a : OnePoint K)) (e + 1))⁻¹ *
            (w741098 (w004295 (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (w741098 (w004295 (a : OnePoint K)) e)⁻¹ := by
          rw [w789918]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (w741098 (w004295 (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold w194193
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, w620242 (Or.inr (Nat.le_succ e))]

end w738162

def w392221 (v : ZMod P) : w637941 P := ((v.val : ℕ) : w637941 P)

def w155892 (v : ZMod P) : OnePoint (w637941 P) := (w392221 P v : OnePoint (w637941 P))

def w331390 (𝔟 : w657597 A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) q e)

def v121985 (𝔟 : w657597 A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.v857391 - w322504.w553964 (w331390 P 𝔟 v q)

theorem w366236 {K : Type} [Field K] (e : ℕ) : w271316 (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [w271316, trunc]

theorem w088370 (𝔟 : w657597 A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := w458811 P 𝔟 0 1 e
  rw [w366236] at hmul
  calc (w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) q e)
      = ((w682873 P 𝔟 e).map (trunc (w637941 P) (e + 1) e)).map (w194193 (w004295 (w155892 P v)) q (e + 1)) := by
        rw [v747052.Sub.v708928, w155892, w274560]
    _ ≤ (w682873 P 𝔟 (e + 1)).map (w194193 (w004295 (w155892 P v)) q (e + 1)) := v747052.Sub.v146988 _ hmul

theorem w131377 {K : Type} [Field K] {M : w322504.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (w194193 (w004295 s) q e) = (S.v663963 (w741098 (w004295 s) e)).map (trunc K q e) := by
  have hu := w093622 s e
  unfold w194193
  rw [← v747052.Sub.v708928, v747052.Sub.w922803 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem w910015 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (v : ZMod P) (q : ℕ) :
    w331390 P 𝔟 v q ≤ (w692982 P 𝔟).w324956 (w004295 (w155892 P v)) q := by
  refine iSup_le fun e => ?_
  rw [w131377]
  unfold w657597.w324956
  exact le_iSup_of_le e (v747052.Sub.v146988 _ (v747052.Sub.v698166 _ ((w516638 P h).2.2.2 e)))

theorem w872889 {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    w322504.w553964 S ≤ w322504.w553964 T :=
  w322504.w367611.monotone h

theorem w470873 (𝔟 : w657597 A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => w322504.w553964 (M := (A.res P).M) ((w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) q e)))
      Filter.atTop (nhds (w322504.w553964 (w331390 P 𝔟 v q))) := by
  have hmono := w088370 P 𝔟 v q
  have hle : ∀ e, (w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) q e) ≤ w331390 P 𝔟 v q :=
    fun e => le_iSup (fun e => (w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := w322504.w892116 _ hmono ⟨w322504.w553964 (w331390 P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact w872889 (hle e)⟩
  have h1 : w322504.w553964 (w331390 P 𝔟 v q) ≤ w322504.w553964 b := w872889 (iSup_le hb)
  have h2 : w322504.w553964 b ≤ w322504.w553964 (w331390 P 𝔟 v q) :=
    le_of_tendsto' ht fun e => w872889 (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem w866371 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (v : ZMod P) (q : ℕ) : 0 ≤ v121985 P 𝔟 v q := by
  have hg : (w004295 (w155892 P v)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have h1 := w872889 (w910015 P h v q)
  rw [(w692982 P 𝔟).w476950 hg q, (w516638 P h).2.1] at h1
  unfold v121985
  linarith

theorem w944921 (𝔟 : w657597 A.M) (v : ZMod P) (q : ℕ) :
    (w331390 P 𝔟 v (q + 1)).map (trunc (w637941 P) q (q + 1)) = w331390 P 𝔟 v q := by
  unfold w331390
  rw [w322504.v818941]
  refine iSup_congr fun e => ?_
  rw [v747052.Sub.v708928]
  unfold w194193
  rw [← Matrix.mul_assoc, w620242 (Or.inl (Nat.le_succ q))]

theorem v289214 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (v : ZMod P) : Monotone fun q => v121985 P 𝔟 v q := by
  have hg : (w004295 (w155892 P v)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := w322504.w361357 (trunc (w637941 P) q (q + 1)) (w331390 P 𝔟 v (q + 1))
  rw [w944921] at hsplit
  have w513829 := w322504.w361357 (trunc (w637941 P) q (q + 1)) ((w692982 P 𝔟).w324956 (w004295 (w155892 P v)) (q + 1))
  rw [(w692982 P 𝔟).w147143 hg (Nat.le_succ q), (w692982 P 𝔟).w476950 hg, (w692982 P 𝔟).w476950 hg,
    (w516638 P h).2.1] at w513829
  have hk := w872889 (inf_le_inf_right (v747052.Sub.v663963 (trunc (w637941 P) q (q + 1)) ⊥) (w910015 P h v (q + 1)))
  push_cast at w513829
  show v121985 P 𝔟 v q ≤ v121985 P 𝔟 v (q + 1)
  unfold v121985
  push_cast
  linarith

theorem w854693 : (A.res P).M.v296260 = 1 := by
  have h1 : A.M.v296260 = 1 := by rw [← w322504.w948958]; exact w080701.w280452 A
  show w322504.w553964 (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.w058615 P, A.w884336 P]
  exact h1

theorem w771813 (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.v296260 = 1 := by rw [← w322504.w948958]; exact w080701.w280452 A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := w322504.w367611 hlt
  rw [A.w884336 P, w322504.w038050, w322504.w038050, w854693 P, h1] at h
  exact lt_irrefl _ h

theorem w516836 (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := w322504.w367611 hlt
  rw [A.w884336 P, w322504.w629957, w322504.w629957] at h
  exact lt_irrefl _ h

theorem w731485 {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem w816792 (v : ZMod P) (q : ℕ) : v121985 P (w657597.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.v296260 = 1 := by rw [← w322504.w948958]; exact w080701.w280452 A
  have hF : w682873 P (w657597.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [w682873, w657597.w951173, w771813]
  have w513829 : w331390 P (w657597.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, w131377, v747052.Sub.v726718, w731485, v747052.Sub.v117787]
  unfold v121985
  rw [w513829, w322504.w038050, w854693 P, w657597.w729159, w322504.w038050, h1]
  simp

theorem w265139 (v : ZMod P) (q : ℕ) : v121985 P (w657597.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have w513829 : w331390 P (w657597.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [w682873, w657597.w068711, w516836, v747052.Sub.v985778]
  unfold v121985
  rw [w513829, w657597.w729159]
  simp [w322504.w629957]

theorem w019292 (c : w569116 A.M) (f : w657597 A.M → ℝ) (htop : f (w657597.const ⊤) = 0)
    (hbot : f (w657597.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have w602219 : ∀ 𝔟 : w657597 A.M, 𝔟 ≤ w657597.const ⊤ := fun 𝔟 =>
    w657597.v186788.2 fun e => by rw [w657597.w951173]; exact le_top
  have w840731 : ∀ 𝔟 : w657597 A.M, w657597.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    w657597.v186788.2 fun e => by rw [w657597.w068711]; exact bot_le
  have w579418 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = w657597.const ⊤ :=
        le_antisymm (w602219 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = w657597.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (w840731 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, w579418 a ha, norm_zero]

def v166931 (c : w569116 A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, v121985 P (c.step a) v q

theorem w899436 (c : w569116 A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => v121985 P (c.step a) v q :=
  w019292 c (fun 𝔟 => v121985 P 𝔟 v q) (w816792 P v q) (w265139 P v q)

theorem w914768 (c : w569116 A.M) (v : ZMod P) (q : ℕ) : 0 ≤ v166931 P c v q :=
  MeasureTheory.integral_nonneg fun a => w866371 P (c.deg a) v q

theorem w275926 (c : w569116 A.M) (v : ZMod P) : Monotone fun q => v166931 P c v q := fun _ _ w724704 =>
  MeasureTheory.integral_mono (w899436 P c v _) (w899436 P c v _)
    fun a => v289214 P (c.deg a) v w724704

end w883580
