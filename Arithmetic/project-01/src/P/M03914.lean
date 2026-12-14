import P.M62391

namespace w823596

open Complex w823596.w686899 w823596.w454763 Filter Topology

noncomputable def w318533 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

theorem w318784 : w632472 w318533 := ⟨Prod.fst, Computable.fst, fun a n => by simp [w318533]⟩

theorem w926212 (w : ℂ) (m : ℕ) : ∃ t, ‖w318533 t - w‖ ≤ 2 / (m + 1) := by
  refine ⟨((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m), ?_⟩
  have h0 : (0 : ℝ) < m + 1 := by positivity
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : w318533 ((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m) - w =
      (((⌊w.re * (m + 1)⌋ - w.re * (m + 1) : ℝ) : ℂ) +
        ((⌊w.im * (m + 1)⌋ - w.im * (m + 1) : ℝ) : ℂ) * I) / ((m + 1 : ℝ) : ℂ) := by
    conv_lhs => rw [← re_add_im w]
    simp only [w318533, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    push_cast
    field_simp
    ring
  have h3 : ∀ x : ℝ, ‖((⌊x⌋ - x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  rw [h2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) h0.le
  rw [norm_mul, norm_I]
  linarith [h3 (w.re * (m + 1)), h3 (w.im * (m + 1))]

variable [Primcodable w340002]

noncomputable def w585755 (j : ℕ) : w340002 := (Encodable.decode j).getD 0

@[fun_prop] theorem w801925 {A : Type} [Primcodable A] {j : A → ℕ} (h : Computable j) :
    Computable fun a => w585755 (j a) :=
  (Computable.option_getD Computable.decode (Computable.const _)).comp h

def w683852 (d : ℕ → ℕ) (k : ℕ) (r : List ((ℤ × ℤ) × ℕ)) : Prop :=
  ∀ l ∈ w592268 (List.range (d k + 1)) k,
    w747287 ((List.range k).map fun j => (l.getD j 0 : w340002) * w585755 j).sum
      (∑ j ∈ Finset.range k, (l.getD j 0 : ℂ) * w318533 (r.getD j ((0, 0), 0))) (k + 1)

theorem w683852.v382633 [w064767] {d : ℕ → ℕ} (hd : Computable d) :
    REPred fun x : ℕ × List ((ℤ × ℤ) × ℕ) => w683852 d x.1 x.2 :=
  w454763.w998919 (p := fun y : (ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ =>
    w747287 ((List.range y.1.1).map fun j => (y.2.getD j 0 : w340002) * w585755 j).sum
      (∑ j ∈ Finset.range y.1.1, (y.2.getD j 0 : ℂ) * w318533 (y.1.2.getD j ((0, 0), 0))) (y.1.1 + 1))
    (w747287.v382633 (by fun_prop) (w632472.w431746
      (s := fun y : ((ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ) × ℕ =>
        (y.1.2.getD y.2 0 : ℂ) * w318533 (y.1.1.2.getD y.2 ((0, 0), 0)))
      ((w632472.v284890 (by fun_prop)).mul (w318784.comp (by fun_prop))) (by fun_prop)) (by fun_prop))
    (by fun_prop)

theorem w683852.w305471 (d : ℕ → ℕ) (e : w340002 →+* ℂ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r, w683852 d k r ∧ ∀ j < k, ‖w318533 (r.getD j ((0, 0), 0)) - e (w585755 j)‖ < η := by
  choose a ha using w926212
  let r : ℕ → List ((ℤ × ℤ) × ℕ) := fun m => (List.range k).map fun j => a (e (w585755 j)) m
  have h1 : ∀ j < k, Tendsto (fun m => w318533 ((r m).getD j ((0, 0), 0))) atTop (𝓝 (e (w585755 j))) := by
    intro j hj
    have : ∀ m, (r m).getD j ((0, 0), 0) = a (e (w585755 j)) m := fun m => by simp [r, hj]
    simp only [this]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ha _ m) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 : ∀ᶠ m in atTop, w683852 d k (r m) := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun l _ => ?_
    refine Tendsto.eventually (p := fun ρ => w747287 _ ρ (k + 1)) ?_ (w747287.w305471 e _ (k + 1))
    rw [w622797, map_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    simpa using (h1 j (Finset.mem_range.1 hj)).const_mul (l.getD j 0 : ℂ)
  have h3 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k,
      ‖w318533 ((r m).getD j ((0, 0), 0)) - e (w585755 j)‖ < η :=
    (eventually_all_finset _).2 fun j hj =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (h1 j (Finset.mem_range.1 hj))).eventually
        (gt_mem_nhds hη)
  obtain ⟨m, h4, h5⟩ := (h2.and h3).exists
  exact ⟨r m, h4, fun j hj => h5 j (Finset.mem_range.2 hj)⟩

theorem w683852.sound {L : ℕ → List (List w340002)}
    (hL : ∀ k w660904, w660904 ∈ L k ↔ ∃ g : RingAut w340002, ((List.range k).map w585755).map g = w660904) {k : ℕ}
    {r : List ((ℤ × ℤ) × ℕ)} (h : w683852 (fun k => (L k).length) k r) :
    ∃ e : w340002 →+* ℂ, ∀ j < k, ‖e (w585755 j) - w318533 (r.getD j ((0, 0), 0))‖ < 1 / 2 ^ k := by
  obtain ⟨e⟩ := w827905
  obtain ⟨t, ht, h1⟩ := w675483 (k := k) (L k) (ε := 1 / 2 ^ k)
    (fun t j => e (t.getD j 0) - w318533 (r.getD j ((0, 0), 0))) fun l => by
      obtain ⟨e', w681963⟩ := (h (List.ofFn fun j => (l j : ℕ)) (w922530.2 ⟨by simp, fun a ha => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        exact List.mem_range.2 (l j).2⟩)).sound
      obtain ⟨σ, hσ⟩ := w424419 e e'
      refine ⟨_, (hL k _).2 ⟨σ, rfl⟩, ?_⟩
      rw [w622797, map_sum, ← Finset.sum_sub_distrib, Finset.sum_range] at w681963
      refine lt_of_eq_of_lt (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
        (w681963.trans_eq (by ring))
      simp [hσ, mul_sub]
  obtain ⟨σ, rfl⟩ := (hL k t).1 ht
  refine ⟨e.comp (σ : w340002 →+* w340002), fun j hj => ?_⟩
  simpa [hj] using h1 ⟨j, hj⟩

local notation "w113919" => List ((ℤ × ℤ) × ℕ) × ℕ

set_option maxHeartbeats 1600000 in
theorem w119457 [w064767] : ∃ r : ℕ → List ((ℤ × ℤ) × ℕ), Computable r ∧ ∀ k,
    (∃ e : w340002 →+* ℂ, ∀ j < k + 1,
      ‖e (w585755 j) - w318533 ((r (k + 1)).getD j ((0, 0), 0))‖ < 1 / 2 ^ (k + 1)) ∧
    ∀ j < k + 1, ‖w318533 ((r (k + 2)).getD j ((0, 0), 0)) - w318533 ((r (k + 1)).getD j ((0, 0), 0))‖ <
      1 / 2 ^ k := by
  obtain ⟨J, w630743, w367541⟩ := w046291.w252069 w779189
  let L : ℕ → List (List w340002) := fun k => J ([], (List.range k).map w585755)
  have hL : ∀ k w660904, w660904 ∈ L k ↔ ∃ g : RingAut w340002, ((List.range k).map w585755).map g = w660904 :=
    fun k w660904 => by simp only [L, w367541]; simp
  have hd : Computable fun k => (L k).length := by simp only [L]; fun_prop
  obtain ⟨P, p1, -, p2⟩ := w502051 (w683852.v382633 hd)
  have c1 : REPred fun y : ((ℕ × (w113919)) × (w113919)) × ℕ =>
      ‖w318533 (y.1.2.1.getD y.2 ((0, 0), 0)) - w318533 (y.1.1.2.1.getD y.2 ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1.1‖ :=
    ((w318784.comp (by fun_prop)).v121055 (w318784.comp (by fun_prop))).v269580
      ((w632472.v284890 (Computable.const 2)).mul (w024893 (by fun_prop)))
  have c2 : ∀ k : ℕ, ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ k‖ = 1 / 2 ^ k + 1 / 2 ^ k := fun k => by
    rw [← two_mul]; simp
  have w915672 : ComputablePred fun y : (ℕ × (w113919)) × (w113919) => P ((y.1.1 + 1, y.2.1), y.2.2) :=
    w536098 p1 (g := fun y : (ℕ × (w113919)) × (w113919) => ((y.1.1 + 1, y.2.1), y.2.2)) (by fun_prop)
  have w905775 : ComputablePred fun y : (ℕ × (w113919)) × (w113919) => P ((y.1.1, y.1.2.1), y.1.2.2) :=
    w536098 p1 (g := fun y : (ℕ × (w113919)) × (w113919) => ((y.1.1, y.1.2.1), y.1.2.2)) (by fun_prop)
  have w550517 : Computable fun y : (ℕ × (w113919)) × (w113919) => List.range y.1.1 := by fun_prop
  have w383179 : REPred fun y : (ℕ × (w113919)) × (w113919) => ∀ j ∈ List.range y.1.1,
      ‖w318533 (y.2.1.getD j ((0, 0), 0)) - w318533 (y.1.2.1.getD j ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖ := w454763.w998919 c1 w550517
  obtain ⟨F, f1, f2⟩ := w658861 (r := fun y : (ℕ × (w113919)) × (w113919) => P ((y.1.1 + 1, y.2.1), y.2.2) ∧
      (¬ P ((y.1.1, y.1.2.1), y.1.2.2) ∨ ∀ j ∈ List.range y.1.1,
        ‖w318533 (y.2.1.getD j ((0, 0), 0)) - w318533 (y.1.2.1.getD j ((0, 0), 0))‖ <
          ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖))
    (w454763.w730882 w915672.to_re (w454763.w535605 w905775.not.to_re w383179)) fun y => by
      by_cases hy : P ((y.1, y.2.1), y.2.2)
      · obtain ⟨e, he⟩ := w683852.sound hL ((p2 _).2 ⟨_, hy⟩)
        obtain ⟨r, r1, r2⟩ := w683852.w305471 (fun k => (L k).length) e (y.1 + 1)
          (η := 1 / 2 ^ y.1) (by positivity)
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        refine ⟨(r, n), hn, .inr fun j hj => ?_⟩
        have : j < y.1 := List.mem_range.1 hj
        rw [c2]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (e (w585755 j)) _).trans_lt
          (add_lt_add (r2 j (by omega)) (he j this))
      · obtain ⟨e⟩ := w827905
        obtain ⟨r, r1, -⟩ := w683852.w305471 (fun k => (L k).length) e (y.1 + 1) one_pos
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        exact ⟨(r, n), hn, .inl hy⟩
  obtain ⟨s, hs, s1⟩ : ∃ s : ℕ → w113919, Computable s ∧ ∀ n, s (n + 1) = F (n, s n) :=
    ⟨fun z => (List.range z).foldl (fun x n => F (n, x)) ([], 0),
      by fun_prop, fun n => by simp [List.range_succ]⟩
  have s2 : ∀ k, P ((k + 1, (s (k + 1)).1), (s (k + 1)).2) := fun k => by
    rw [s1]; exact (f2 (k, s k)).1
  refine ⟨fun k => (s k).1, by fun_prop, fun k => ⟨w683852.sound hL ((p2 _).2 ⟨_, s2 k⟩), fun j hj => ?_⟩⟩
  have := (f2 (k + 1, s (k + 1))).2.resolve_left (not_not.2 (s2 k)) j (List.mem_range.2 hj)
  rw [c2, ← s1] at this
  exact this.trans_eq (by ring)

theorem w881160 [w064767] : ∃ e : w340002 →+* ℂ, w632472 e := by
  obtain ⟨r, hr, h⟩ := w119457
  choose w hw using fun k => (h k).1
  obtain ⟨e, he⟩ := w946637.v607141 (hyperfilter ℕ) (fun k z => w k z) (by simp) (by simp) (by simp)
  have h1 : ∀ m j, j < m + 1 → ∀ k, m ≤ k →
      ‖w318533 ((r (k + 1)).getD j ((0, 0), 0)) - w318533 ((r (m + 1)).getD j ((0, 0), 0))‖ ≤
        2 / 2 ^ m - 2 / 2 ^ k := by
    intro m j hj k hk
    induction hk with
    | refl => simp
    | @step k hk ih =>
      have := (h k).2 j (by have : m ≤ k := hk; omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add this.le ih).trans_eq ?_)
      rw [Nat.succ_eq_add_one]
      ring
  refine ⟨e, fun x => (r (Encodable.encode x.1 + x.2 + 1 + 1)).getD (Encodable.encode x.1) ((0, 0), 0),
    by fun_prop, fun z n => ?_⟩
  obtain ⟨k, w456038, w475049⟩ := ((he z).and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop (Encodable.encode z + n + 1)))).exists
  have a1 := hw k (Encodable.encode z) (by omega)
  have a2 := h1 (Encodable.encode z + n + 1) (Encodable.encode z) (by omega) k w475049
  have a3 : w585755 (Encodable.encode z) = z := by simp [w585755]
  rw [a3, w456038] at a1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a1.le a2).trans ?_)
  have w560602 : (2 : ℝ) / 2 ^ (Encodable.encode z + n + 1) ≤ 1 / 2 ^ n := by
    rw [pow_succ, mul_comm, ← div_div, div_self two_ne_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have w531508 : (1 : ℝ) / 2 ^ (k + 1) ≤ 2 / 2 ^ k := by
    have : (1 : ℝ) / 2 ^ (k + 1) = 2 / 2 ^ k / 4 := by ring
    have : (0 : ℝ) < 2 / 2 ^ k := by positivity
    linarith
  linarith

end w823596
