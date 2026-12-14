import P.M81163
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def w760012 (M : ℕ) (T : w300491 (g + r)) (O : ValuationSubring ℂ) (c : w570889 r → w529675 g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def w912599 {M : ℕ} (c : w570889 r → w529675 g M) (m : w892880 r) : w247873 g r M × w247873 g r M := ((some m, c (some m)), (none, c none))
def w851932 (M : ℕ) (T : w300491 (g + r)) (k : w870640) (c : w570889 r → w529675 g M) (a : w892880 r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ w704813 M T O ∧ w760012 M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (w022064 (co M T) (w912599 c m)) = O.valuation (π : ℂ) ^ a m
def w219224 (a : w892880 r → ℤ) : w599178 r ℚ := (w685159 a).map Int.cast

theorem w111565 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem w274158 {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem w698425 {M : ℕ} {T : w300491 (g + r)} {O : ValuationSubring ℂ} {c : w570889 r → w529675 g M} (b : w760012 M T O c) {a : w892880 r → ℤ}
    {γ : O.ValueGroup} (w331914 : γ ≠ 0) (h : ∀ m, O.valuation (w022064 (co M T) (w912599 c m)) = γ ^ a m) {𝔲 : Sub r} {κ : w599178 r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, w693447 κ m = a m) : ¬ v261831 M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← w274158 w331914]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem w732435 (k : w870640) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := w527224.w456837.w405995 (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((w527224.w456837.w559312 _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((w527224.w456837.w042375 _ O _ _).1 e.le) ((w527224.w456837.w042375 _ O _ _).1 e.ge)
  refine ⟨π, (w527224.w456837.w559312 _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem w640257 (a : w892880 r → ℤ) (m : w892880 r) : w693447 ((2 : ℚ)⁻¹ • w219224 a) m = a m := by
  have : w219224 a = w685159 fun m => (a m : ℚ) := by ext i j; simp [w219224, w685159, apply_ite (Int.cast : ℤ → ℚ)]
  rw [w693447, smul_mulVec, dotProduct_smul, this, w364409, smul_eq_mul]
  ring
theorem w472477 (a : w892880 r → ℤ) : w886607 (Submodule.span ℚ {w219224 a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((w454217 a).map _).smul c
theorem w467039 {a : w892880 r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : w591806 (Submodule.span ℚ {w219224 a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, w685159 a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [w685159, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem w826661 {𝔩 : Lie (g + r)} {N : ℕ} (h : w591806 𝔩.toSubmodule N) : w117227 𝔩 N := ⟨1, w642562.G.w893815, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [v886128])⟩⟩)⟩
theorem w768001 (E : Ext) (M : ℕ) (a : w892880 r → ℤ) {X : w300491 (g + r)} (hX : X ∈ w982834 g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, w022064 (co M X₁) i = w022064 (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := w809604 h
  have e : w292559 ℂ (w219224 a) = w685159 fun m => (a m : ℂ) := by ext i j; simp [w219224, w685159, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + v394629 g (w • w292559 ℂ (w219224 a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, w811916 E M hX ((w454217 _).smul w), w633832, ← w228187]
    congr 2
    cases o
    · simp [w282966]
    · rw [w858587]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [w022064, w022064, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.w222759.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (w472477 a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (w756336 (Submodule.mem_span_singleton_self _)), rfl⟩

theorem w059922 (E : Ext) (h0 : v019152) (wt : w930260) {M n q : ℕ} {A W : ℝ} (w160042 : 0 < A) (w492572 : 0 ≤ W)
    (hq : Fintype.card (w247873 g r M) ^ 2 ≤ q) {T T' : w300491 (g + r)} {k : w870640} [NumberField k] {y y'} (hT : w703009 M T k y)
    (hT' : w703009 M T' k y') (c : w570889 r → w529675 g M) {a : w892880 r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) T, ∀ T₁' ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) T',
      ∀ (K : w870640) [NumberField K] z z', w703009 M T₁ K z → w703009 M T₁' K z' →
      w654877 K (fun O => w337852 (w022064 (co M T₁)) (w022064 (co M T₁')) O ∧ w704813 M T₁' O ∧ ¬ v261831 M ⊥ T₁' O) (ht z / A + W)) :
    w654877 k (fun O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w851932 M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have w253539 := w552000 y
  refine w842738 (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, w837908, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have w464246 : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : w022064 (co M T') (w912599 c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => w837908 (Subtype.ext x)) this.symm
  obtain ⟨η, w512593, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (w022064 (co M T') (w912599 c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := w809604 (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), w714227 _, by rw [← w228187, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := w768001 E M a hT'.1 w512593
  obtain ⟨S, cS, w542968⟩ := v852754 a1 (w022064 (co M T) (w912599 c m₁))⁻¹
  have w236154 : ∀ (σ : ℂ ≃+* ℂ) x, (w022064 (co M T') = fun i => σ (w022064 (co M T) i)) → σ x = η →
      x ^ a m₁ = (w022064 (co M T) (w912599 c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine w322135 (w430143 wt S (fun x O => w851932 M T' k c a O ∧ ∃ σ, w521768 O σ ∧
    (w022064 (co M T') = fun i => σ (w022064 (co M T) i)) ∧ σ x = η) (fun x _ => w842738 (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, w542968 _ (w236154 σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (w464246 m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := w236154 σ₂ x e₂ x₂
  have mk : ∀ i, w022064 (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, w022064 (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := w782765 k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := w782765 K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := w086941 K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := w768001 E M a hT.1 (η := x) fun e => w512593 (by rw [← x₂, e, map_zero])
  have w247127 := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine w322135 (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (w464246 m₁))) (w464246 m₁)).trans_eq (by ring))) w247127) ?_ ?_
  · rintro O ⟨⟨-, w113447, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := w111565 a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using w113447 s,
      w698425 (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [w693447]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [w912599, ← mul_zpow, one]
  · have hx' : v246913 x ≤ ht y := (w938261 h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, w912336 h0 k (mk _), ← hT.2.2]; simpa using w929707 h0 y _)
    have w085426 : ∀ o : w570889 r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, w464246 m]
    have s : ∑ i : w247873 g r M × w247873 g r M, v246913 (w022064 (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (v246913 (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (w713040 h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [w912336 h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (w436419 h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (w085426 _) (w085426 _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← w711638 h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [w711638 h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) w160042.le)
      (le_mul_of_one_le_left w492572 (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem w688784 {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (w160042 : 0 < A) (w970999 : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 w160042.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem w444971 (E : Ext) (h0 : v019152) : w642562.w731021 := by
  intro lw wt w927159 _ w841755 _ _ _ w021248 _ rc g
  refine w583910 (w258983 (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, w113447, -⟩ := l.2.1 g (.inl rfl)
  replace w841755 := w841755 g r M _ _ w113447
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have w567507 := (((w682678.const 3).mul ((w682678.const q).pow 2)).mul w682678.v011996).add w682678.v224196
  have w851574 := (((w682678.const (Fintype.card (w570889 r → w529675 g M))).mul (((w682678.v224196.mul w567507).add w682678.v122109).pow (Fintype.card (w892880 r)))).mul
    (w567507.mul ((w567507.mul w567507).mul (w682678.v122109.add ((w682678.const q).mul (w682678.v224196.mul w567507)))))).add w682678.v122109
  have w518100 := (((w682678.const 3).mul w682678.v011996).mul w851574).pow cc
  obtain ⟨c, hc⟩ := ((w518100.add (w851574.mul w518100)).add (w682678.const M)).add ((w682678.const 3).mul w567507)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, w570428⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc w570428
  have w042989 : 0 ≤ F := (Nat.cast_nonneg n).trans w570428
  obtain ⟨Z, w512847⟩ : ∃ Z : ℝ, Fintype.card (w570889 r → w529675 g M) * (2 * F + 1) ^ Fintype.card (w892880 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [w512847] at hc
  have w970999 : 1 ≤ Z := w512847 ▸ le_add_of_nonneg_left (by positivity)
  have w800264 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ w800264
  have w492572 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc w492572
  have w048403 : 0 ≤ Z * W := by positivity
  have w487082 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have w253539 := w552000 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, w654877 k (fun O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧
      (w704813 M T' O ∧ ¬ v261831 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : w892880 r → ℤ) O, (∀ m, |a m| ≤ n) → w851932 M T' k c a O → Q O → v482476 g (Submodule.span ℚ {w219224 a}) ≤ w240665 𝔲 T' →
        ∀ T₁ ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) T, ∀ T₁' ∈ w228282.v460018 (v482476 g (Submodule.span ℚ {w219224 a})) T',
        ∀ (K : w870640) [NumberField K] z z', w703009 M T₁ K z → w703009 M T₁' K z' → w654877 K (fun O => w337852 (w022064 (co M T₁))
          (w022064 (co M T₁')) O ∧ w704813 M T₁' O ∧ ¬ v261831 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      w654877 k (fun O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w704813 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q w247127 H
    refine w842738 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := w506856 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have w187560 := w430143 (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => w322135 ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (w554253 h0 k (y' i) ▸ w929707 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have w850106 := w430143 (Q := fun O => ∃ c, ∃ a : w892880 r → ℤ, (∀ m, |a m| ≤ n) ∧ w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w851932 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : w892880 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => w337852 (w022064 (co M T)) (w022064 (co M T')) O ∧ w851932 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => w842738 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine w322135 (w059922 E h0 wt (by linarith) w492572 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨w747348, w583709, w462446, -, π, w810668, w623347, w355749⟩ := b
        obtain ⟨_, s, rfl⟩ := (w933283 E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (w228282.v804134 T').smul_mem (t * 2) (w927159 g M l r T' k y' O π p.1 _ p.2 hT' w747348 w583709 w810668 w623347
          (((w454217 p.2).map _).smul _) w462446 fun o => ⟨w640257 p.2 o, w355749 o⟩)
        rw [w651891 _ _ _ _ _ E.w222759.1, smul_smul] at this
        exact le_sup_left (b := v482476 g 𝔲) (by simpa [w219224] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine w322135 (w122535 wt M0 (w359202 wt w247127 (w359202 wt (w322135 w187560 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (w552000 y') (Nat.cast_nonneg n)))) w850106 fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (w688784 w253539 (by linarith) w970999 q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, w902116, hQ⟩, w910977⟩
      refine or_iff_not_imp_left.2 fun w408590 => or_iff_not_imp_left.2 fun w902915 => ?_
      obtain ⟨π, w553975, w837908, w875373⟩ := w732435 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => w837908 (Subtype.ext x)
      have w910061 : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (w841755.off T' hT'.1).2 o
          have : Nonempty (w529675 g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using w910061
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => w875373 (y' (w912599 s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => w902915 ⟨_, ne none (some m), π, w553975, ?_⟩,
        le_of_not_gt fun x => w902915 ⟨_, ne (some m) none, π, w553975, ?_⟩⟩, mv, ⟨w910977, w902116, hs, fun z => w408590 ⟨mv, ⟨w902116,
          w698425 hs v0 ha' (zero_mem _) fun m => by simp [w693447, z]⟩, hQ⟩, π, w553975, w837908, ha'⟩, hQ⟩
      · rw [hT'.2.2, w022064, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) w553975.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) w553975.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← w512847]
      push_cast
      calc _ ≤ Fintype.card (w570889 r → w529675 g M) * (2 * F + 1) ^ Fintype.card (w892880 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => w322135 (key (fun _ => True) (w322135 (r1.resolve_right fun x => nb
      (w623061 x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun w706241 => key _ (r2.resolve_right fun x => w706241
      (w996828 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (w463892 hu (w472477 a)) p p').1.resolve_right fun x => nb (w623061
      (w828759 E w021248 hu (w472477 a) (w467039 ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : w219224 a ∈ 𝔲 := by_contra fun w183657 => w706241 ⟨_, (((E.w222759.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (w472477 a)).2.1,
    fun X x => ⟨x.1, w819045 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := w809121 E hT'.1 (S := w292559 ℂ (w219224 a)) (((w454217 a).map _).map _)
      obtain ⟨S, s, e'⟩ := (w980790 E).1 (sub ⟨x, (w980790 E).2 ⟨_, w756336 (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, w108492 _ _ _ _ _ _ _ _ E.w222759.1] at e'
      exact w183657 (w230034 (e'.2.2.2 ▸ s)),
    w826661 ((w202625 E (w472477 a)).2 _ (w799569 (w467039 ha) (Nat.le_add_right _ _)))⟩
  have w079641 := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, w462446, -, π, -, w623347, w355749⟩ := b
  have no := hQ.resolve_right (w698425 w462446 ((map_ne_zero _).2 fun x => w623347 (Subtype.ext x)) w355749 (𝔲.smul_mem _ hk) (w640257 a))
  exact w322135 ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => w706241 (w208559 E hu w079641 (w467039 ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (w674301 E (fun γ h => ((w841755.mem γ).1 h).1) hT'.1
      ⟨w.1, w819045 (w061898 E w079641) w.2⟩ ⟨w'.1, w819045 (w061898 E w079641) w'.2⟩ o)⟩) le_rfl
end w228282.w580425
