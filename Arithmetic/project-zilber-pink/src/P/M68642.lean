import Mathlib

set_option autoImplicit false

namespace w581521.v974137.T
open MvPowerSeries Finsupp

variable {n : ℕ} {K : Type*} [CommRing K] {v : AbsoluteValue K ℝ} (w173738 : IsNonarchimedean v) {ρ : ℝ} (hρ : 0 < ρ)
noncomputable def v115716 (v : AbsoluteValue K ℝ) (ρ : ℝ) (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : ℝ :=
  v (coeff I f) * ρ ^ I.degree
include w173738

theorem w745503 {ι : Type*} (s : Finset ι) (F : ι → K) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (h : ∀ x ∈ s, v (F x) * w < b) :
    v (∑ x ∈ s, F x) * w < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (mul_le_mul_of_nonneg_right (w173738 _ _) hw).trans_lt ?_
    rw [max_mul_of_nonneg _ _ hw]
    exact max_lt (h a (Finset.mem_insert_self ..)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem v812981 {ι : Type*} (s : Finset ι) (F : ι → K) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (h : ∀ x ∈ s, v (F x) * w ≤ b) :
    v (∑ x ∈ s, F x) * w ≤ b :=
  le_of_forall_gt fun _ hc => w745503 w173738 s F hw (hb.trans_lt hc) fun x hx => (h x hx).trans_lt hc
include hρ

omit w173738 in
theorem w748896 (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : 0 ≤ v115716 v ρ f I :=
  mul_nonneg (v.nonneg _) (pow_pos hρ _).le

omit w173738 hρ in
theorem w539744 (f g : MvPowerSeries (Fin n) K) {I : Fin n →₀ ℕ} {x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
    (hx : x.1 + x.2 = I) : v (coeff x.1 f * coeff x.2 g) * ρ ^ I.degree = v115716 v ρ f x.1 * v115716 v ρ g x.2 := by
  rw [← hx, map_add, pow_add, map_mul, v115716, v115716]; ring

theorem w977174 {f g : MvPowerSeries (Fin n) K} {b c : ℝ} {I : Fin n →₀ ℕ} (hf : ∀ J, J.degree ≤ I.degree → v115716 v ρ f J ≤ b)
    (hg : ∀ J, J.degree ≤ I.degree → v115716 v ρ g J ≤ c) : v115716 v ρ (f * g) I ≤ b * c := by
  have hb := (w748896 hρ f I).trans (hf I le_rfl)
  rw [v115716, coeff_mul]
  refine v812981 w173738 _ _ (pow_pos hρ _).le (mul_nonneg hb ((w748896 hρ g I).trans (hg I le_rfl))) fun x hx => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have d : x.1.degree + x.2.degree = I.degree := by rw [← e, map_add]
  rw [w539744 f g e]
  exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (w748896 hρ _ _) hb

omit w173738 hρ in
theorem w357826 [Nontrivial K] [NoZeroDivisors K] (I : Fin n →₀ ℕ) : v115716 v ρ (1 : MvPowerSeries (Fin n) K) I = if I = 0 then 1 else 0 := by
  rw [v115716, coeff_one]; split_ifs with h <;> simp [h]

variable [Nontrivial K] [NoZeroDivisors K]
theorem w623729 {f : MvPowerSeries (Fin n) K} {b : ℝ} (hf : ∀ J, v115716 v ρ f J ≤ b) (k : ℕ) : ∀ I, v115716 v ρ (f ^ k) I ≤ b ^ k := by
  induction k with
  | zero => intro I; rw [pow_zero, w357826]; split_ifs <;> simp
  | succ k ih => intro I; rw [pow_succ, pow_succ]; exact w977174 w173738 hρ (fun J _ => ih J) fun J _ => hf J

theorem w622667 {a : Fin n → MvPowerSeries (Fin n) K} {b : ℝ} (ha : ∀ s J, v115716 v ρ (a s) J ≤ b) (d : Fin n →₀ ℕ) :
    ∀ I, v115716 v ρ (d.prod fun s e => a s ^ e) I ≤ b ^ d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => intro I; rw [prod_zero_index, w357826]; split_ifs <;> simp
  | add d e hd he =>
    intro I
    rw [prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, map_add, pow_add]
    exact w977174 w173738 hρ (fun J _ => hd J) fun J _ => he J
  | single s e => intro I; rw [prod_single_index (h := fun s e => a s ^ e) (pow_zero _), degree_single]; exact w623729 w173738 hρ (ha s) e I

theorem w527066 {a : Fin n → MvPowerSeries (Fin n) K} (a0 : ∀ s, constantCoeff (a s) = 0) {b c : ℝ}
    (ha : ∀ s J, v115716 v ρ (a s) J ≤ b) {f : MvPowerSeries (Fin n) K} {I : Fin n →₀ ℕ} (hc : 0 ≤ c)
    (hf : ∀ J, J.degree ≤ I.degree → v115716 v b f J ≤ c) : v115716 v ρ (subst a f) I ≤ c := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero a0
  rw [v115716, coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f I)]
  refine v812981 w173738 _ _ (pow_pos hρ _).le hc fun d _ => ?_
  rw [smul_eq_mul, map_mul, mul_assoc]
  by_cases hd : d.degree ≤ I.degree
  · exact (mul_le_mul_of_nonneg_left (w622667 w173738 hρ ha d I) (v.nonneg _)).trans (hf d hd)
  · have o : (d.degree : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
      refine le_trans ?_ (le_order_prod _ _)
      rw [degree_apply, Nat.cast_sum]
      exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (a0 s)
    rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast not_le.mp hd) o)]
    simpa using hc

theorem w297706 (h1 : ρ < 1) {a : Fin n → MvPowerSeries (Fin n) K} (a0 : ∀ s, constantCoeff (a s) = 0) {ε C : ℝ} (hε : ε < 1)
    (a1 : ∀ s J, v (coeff J (a s)) ≤ 1 ∧ (J.degree = 1 → v (coeff J (a s)) ≤ ε)) {ι : Type*} [Fintype ι]
    {f : ι → MvPowerSeries (Fin n) K} {A : ι → ι → MvPowerSeries (Fin n) K} (hA : ∀ i j J, v (coeff J (A i j)) ≤ C)
    (hf : ∀ i, f i = ∑ j, A i j * subst a (f j)) : ∃ c, ∀ i I, v115716 v ρ (f i) I ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have w382937 : ∀ k : ℕ, ∃ i I, I.degree ≤ k ∧ ∀ j J, J.degree ≤ k → v115716 v ρ (f j) J ≤ v115716 v ρ (f i) I := fun k => by
    obtain ⟨x, hx, h⟩ := Set.exists_max_image _ (fun x : ι × (Fin n →₀ ℕ) => v115716 v ρ (f x.1) x.2)
      ((Set.finite_univ (α := ι)).prod (finite_of_degree_le k)) ⟨(i₀, 0), trivial, by simp⟩
    exact ⟨x.1, x.2, hx.2, fun j J w513829 => h (j, J) ⟨trivial, w513829⟩⟩
  have hC : 0 ≤ C := (v.nonneg _).trans (hA i₀ i₀ 0)
  set q := max ε ρ
  have q0 : 0 < q := lt_max_of_lt_right hρ
  have w087246 : q < 1 := max_lt hε h1
  obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by linarith : 0 < C + 1)) w087246
  have hk' : C * q ^ k₀ < 1 := by
    rw [lt_inv_comm₀ (pow_pos q0 _) (by linarith), ← one_div, lt_div_iff₀ (pow_pos q0 _)] at hk
    nlinarith [pow_pos q0 k₀]
  have ha : ∀ s J, v115716 v ρ (a s) J ≤ q * ρ := fun s J => by
    rw [v115716]
    rcases h : J.degree with _ | _ | m
    · rw [(degree_eq_zero_iff J).mp h, coeff_zero_eq_constantCoeff_apply, a0]; simpa using (mul_pos q0 hρ).le
    · rw [zero_add, pow_one]; exact mul_le_mul_of_nonneg_right (((a1 s J).2 h).trans (le_max_left ..)) hρ.le
    · rw [pow_succ, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (pow_pos hρ _).le (a1 s J).1).trans ?_) hρ.le
      exact (pow_le_of_le_one hρ.le h1.le (by omega)).trans (le_max_right ..)
  obtain ⟨i₁, I₁, -, m₁⟩ := w382937 k₀
  refine ⟨C * v115716 v ρ (f i₁) I₁, fun j J => ?_⟩
  obtain ⟨i, I, hI, m⟩ := w382937 J.degree
  refine (m j J le_rfl).trans (not_lt.mp fun hlt => ?_)
  have n₁ := w748896 (v := v) hρ (f i₁) I₁
  have M0 : 0 < v115716 v ρ (f i) I := (mul_nonneg hC n₁).trans_lt hlt
  have key : v115716 v ρ (∑ j, A i j * subst a (f j)) I ≤ C * max (v115716 v ρ (f i₁) I₁) (q ^ k₀ * v115716 v ρ (f i) I) := by
    rw [v115716, map_sum]
    refine v812981 w173738 _ _ (pow_pos hρ _).le (mul_nonneg hC (le_max_of_le_left n₁)) fun l _ => ?_
    refine w977174 w173738 hρ (fun L _ => (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hρ.le h1.le)).trans (hA ..))
      fun L hL => w527066 w173738 hρ a0 ha (le_max_of_le_left n₁) fun L' hL' => ?_
    have e : v115716 v (q * ρ) (f l) L' = q ^ L'.degree * v115716 v ρ (f l) L' := by rw [v115716, v115716, mul_pow]; ring
    rw [e]
    rcases le_total L'.degree k₀ with h | h
    · exact le_max_of_le_left ((mul_le_of_le_one_left (w748896 hρ _ _) (pow_le_one₀ q0.le w087246.le)).trans (m₁ l L' h))
    · exact le_max_of_le_right (mul_le_mul (pow_le_pow_of_le_one q0.le w087246.le h) (m l L' (by omega)) (w748896 hρ _ _)
        (pow_pos q0 _).le)
  rw [← hf, mul_max_of_nonneg _ _ hC, ← mul_assoc] at key
  exact (key.trans_lt (max_lt hlt (mul_lt_of_lt_one_left M0 hk'))).false

def Ext (v : AbsoluteValue K ℝ) (ρ c : ℝ) (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : Prop :=
  (∀ J, v115716 v ρ f J ≤ c) ∧ c ≤ v115716 v ρ f I ∧ ∀ J, toLex J < toLex I → v115716 v ρ f J < c

omit [Nontrivial K] [NoZeroDivisors K] in
theorem Ext.mul {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {f g : MvPowerSeries (Fin n) K} {I J : Fin n →₀ ℕ}
    (hf : Ext v ρ b f I) (hg : Ext v ρ c g J) : Ext v ρ (b * c) (f * g) (I + J) := by
  have t : ∀ L, toLex L ≤ toLex (I + J) → ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal L).erase (I, J),
      v (coeff x.1 f * coeff x.2 g) * ρ ^ L.degree < b * c := fun L hL x hx => by
    obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [w539744 f g e]
    rcases lt_or_ge (toLex x.1) (toLex I) with h | h
    · exact (mul_le_mul_of_nonneg_left (hg.1 _) (w748896 hρ _ _)).trans_lt (mul_lt_mul_of_pos_right (hf.2.2 _ h) hc)
    rcases lt_or_ge (toLex x.2) (toLex J) with h' | h'
    · exact (mul_le_mul_of_nonneg_right (hf.1 _) (w748896 hρ _ _)).trans_lt (mul_lt_mul_of_pos_left (hg.2.2 _ h') hb)
    rw [← e, toLex_add, toLex_add] at hL
    have e1 : toLex x.1 = toLex I := le_antisymm (not_lt.mp fun k => (add_lt_add_of_lt_of_le k h').not_ge hL) h
    have e2 : toLex x.2 = toLex J := le_antisymm (not_lt.mp fun k => (add_lt_add_of_le_of_lt h k).not_ge hL) h'
    exact (ne (Prod.ext (toLex.injective e1) (toLex.injective e2))).elim
  have w := fun L : Fin n →₀ ℕ => (pow_pos hρ L.degree).le
  refine ⟨fun L => w977174 w173738 hρ (fun _ _ => hf.1 _) fun _ _ => hg.1 _, not_lt.mp fun h => ?_, fun L hL => ?_⟩
  · have s := w745503 w173738 _ _ (w _) (mul_pos hb hc) (t _ le_rfl)
    have e := Finset.add_sum_erase _ (fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => coeff x.1 f * coeff x.2 g)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl : (I, J) ∈ Finset.HasAntidiagonal.antidiagonal (I + J))
    have l := mul_le_mul hf.2.1 hg.2.1 hc.le (w748896 hρ _ _)
    rw [← w539744 f g (x := (I, J)) rfl, eq_add_neg_of_add_eq e, ← coeff_mul] at l
    have := l.trans (mul_le_mul_of_nonneg_right (w173738 _ _) (w _))
    rw [max_mul_of_nonneg _ _ (w _), v.map_neg] at this
    exact (this.trans_lt (max_lt h s)).false
  · rw [v115716, coeff_mul]
    refine w745503 w173738 _ _ (w _) (mul_pos hb hc) fun x hx => t L hL.le x (Finset.mem_erase.mpr ⟨?_, hx⟩)
    rintro rfl
    exact hL.ne (congrArg toLex (Finset.HasAntidiagonal.mem_antidiagonal.mp hx).symm)

omit hρ in
theorem w465160 {f : MvPowerSeries (Fin n) K} (hf : ∀ ρ, 0 < ρ → ρ < 1 → ∃ c, ∀ I, v115716 v ρ f I ≤ c)
    {P : Polynomial (MvPowerSeries (Fin n) K)} (hP : P.Monic) (hc : ∀ i J, v (coeff J (P.coeff i)) ≤ 1)
    (h0 : P.eval f = 0) (I : Fin n →₀ ℕ) : v (coeff I f) ≤ 1 := by
  have main : ∀ ρ, 0 < ρ → ρ < 1 → v115716 v ρ f I ≤ 1 := fun ρ hρ h1 => not_lt.mp fun hI => by
    have s0 := Real.sqrt_pos.mpr hρ
    have s1 : √ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
    obtain ⟨c, hb⟩ := hf _ s0 s1
    have c0 : 0 < c + 1 := by linarith [(w748896 s0 f I).trans (hb I)]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr c0) s1
    have fin : {J | 1 < v115716 v ρ f J}.Finite := (finite_of_degree_le k).subset fun J w513829 => not_lt.mp fun l : k < J.degree => by
      have e : v115716 v ρ f J = √ρ ^ J.degree * v115716 v √ρ f J := by
        rw [v115716, v115716, mul_left_comm, ← mul_pow, Real.mul_self_sqrt hρ.le]
      have := mul_le_mul ((pow_le_pow_of_le_one s0.le s1.le l.le).trans hk.le) ((hb J).trans (le_add_of_nonneg_right zero_le_one))
        (w748896 s0 _ _) (inv_pos.mpr c0).le
      rw [← e, inv_mul_cancel₀ c0.ne'] at this
      exact this.not_gt w513829
    obtain ⟨M, hM, m⟩ := Set.exists_max_image _ (v115716 v ρ f) fin ⟨I, hI⟩
    have hM : 1 < v115716 v ρ f M := hM
    obtain ⟨L, hL, l⟩ := Set.exists_min_image {J | v115716 v ρ f M ≤ v115716 v ρ f J} toLex (fin.subset fun J w513829 => hM.trans_le w513829)
      ⟨M, le_refl (v115716 v ρ f M)⟩
    have M0 := one_pos.trans hM
    have E : Ext v ρ (v115716 v ρ f M) f L := ⟨fun J => (le_or_gt (v115716 v ρ f J) 1).elim (·.trans hM.le) (m J), hL,
      fun J w513829 => not_le.mp fun h => w513829.not_ge (l J h)⟩
    have w199358 : ∀ k : ℕ, Ext v ρ (v115716 v ρ f M ^ k) (f ^ k) (k • L) := fun k => by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, zero_smul]
        refine ⟨fun J => ?_, by simp [w357826], fun J w513829 => ?_⟩
        · rw [w357826]; split_ifs <;> simp
        · rw [w357826, if_neg fun e => w513829.ne (congrArg toLex e)]; exact one_pos
      | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul w173738 hρ (pow_pos M0 _) M0 E
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h0
    have : _ ≤ v (coeff _ _) * _ := (w199358 P.natDegree).2.1
    rw [eq_neg_of_add_eq_zero_right h0, map_neg, v.map_neg, map_sum] at this
    refine this.not_gt (w745503 w173738 _ _ (pow_pos hρ _).le (pow_pos M0 _) fun i hi => ?_)
    refine (w977174 w173738 hρ (fun J _ => mul_le_one₀ (hc i J) (pow_pos hρ _).le (pow_le_one₀ hρ.le h1.le))
      fun J _ => (w199358 i).1 J).trans_lt ?_
    rw [one_mul]; exact pow_lt_pow_right₀ hM (Finset.mem_range.mp hi)
  have w130284 : Filter.Tendsto (fun ρ => v115716 v ρ f I) (nhdsWithin 1 (Set.Iio 1)) (nhds (v115716 v 1 f I)) :=
    ((continuous_const.mul (continuous_pow _)).tendsto 1).mono_left nhdsWithin_le_nhds
  simpa [v115716] using le_of_tendsto w130284 (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) fun ρ h => main ρ h.1 h.2)

end w581521.v974137.T
