import P.M78870
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open NumberField
open w810138.w527224.w456837 (w497977)

theorem w720554 (wt : w930260) {k : w870640} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, w654877 k (P i) (t i)) : w654877 k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem w359202 (wt : w930260) {k : w870640} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : w654877 k P t)
    (h' : w654877 k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : w654877 k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def w678882 {k : w870640} (u : w247873 g r M → k) (w733006 : w570889 r → ℕ) (C N₀ : ℕ) (c₁ : w529675 g M) (a : w247873 g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : v574918 g, ∀ c, w810138.w527224.w263970 b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * w733006 c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * w733006 c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem w035524 (M0 : 0 < M) {T : w300491 (g + r)} {k : w870640} [NumberField k] {y : w247873 g r M × w247873 g r M → k} (hy : w703009 M T k y)
    {U : Finset (w529675 g M)} (hU : w590911 U) (off : ∀ c ∈ U, w228282.co M T (none, c) ≠ 0) {w733006 : w570889 r → ℕ} (n0 : w733006 none = 0)
    (n1 : ∀ o, w733006 o ≤ r ∧ (o ≠ none → 0 < w733006 o)) (C : ℕ) {A : ℕ} (w160042 : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (w910977 : O.valuation (M : ℂ) = 1) (w757149 : ¬ w704813 M T O)
    (w942729 : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : w529675 g M) (a : w247873 g r M → Fin (A + (C + 1) * A * A * r)),
      w678882 (fun c => y (c, none, c₀)) w733006 C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (w529675 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, w382937⟩ := Finite.exists_max fun c => O.valuation (w228282.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 w757149
  obtain ⟨c₁, w087246, w105579⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (w228282.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ w087246))).trans_le (w382937 c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (w228282.co M T x) / O.valuation (w228282.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, w022064, map_div₀]
  have w136914 : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, w022064, w022064, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ w087246)) d0.ne' this.symm
  obtain ⟨π, w837908, w553975, w372150, ord⟩ := w734749 (k := k) pp vp
  have w586492 : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => w837908 (Subtype.ext e))
  have : ∀ x : w247873 g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → w810138.w527224.w263970 b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := w942729 _ x0 π w553975
    have a2 := w942729 ((none, c₀), x) (by rw [w136914]; exact inv_ne_zero x0) π w553975
    rw [w136914, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ w586492 w553975] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ w586492 w553975] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ w586492 w553975, ← e, v]
      exact div_le_one_of_le₀ (w382937 c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ w586492 w553975, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (w382937 c').trans h⟩
  choose b w747348 w583709 w462446 w810668 using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (w462446 (none, c₁) rfl)
  have w564077 : 0 < β := by have := (w810668 _ z0).2 rfl w105579; omega
  have w745446 : β ≤ A := by have := w583709 (none, c₁); omega
  have : ∀ x : w247873 g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * w733006 x.1 : ℕ) := fun x => by
    have w456038 : (C + 1) * A * β * w733006 x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ w745446) (n1 _).1
    have w475049 : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * w733006 x.1 := by
      by_cases h : x.1 = none
      · exact .inl (w462446 x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ w564077)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := w747348 x
    have := w583709 x
    generalize (C + 1) * A * β * w733006 x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have w464246 : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := w464246 c₁; omega
  refine ⟨c₀, c₁, a, w910977, z0, w564077.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, w837908, w553975, w372150,
    fun x h => ?_⟩
  · have := (w810668 _ h).2 rfl cl
    have := w464246 c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * w733006 x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨w747348 x, w583709 x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(w810668 _ h).1, (w810668 _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ w586492.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem w959573 (w123711 : w486896) (l : w326116) (hM : w701186) : w398138 := by
  intro hC h2 wt w747348 _ g M lw r
  classical
  have M0 := w651982 lw
  obtain ⟨m, I, hI⟩ := w984655 g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨w733006, n0, n1⟩ := w933852 r
  obtain ⟨c', 𝒯, w113447, hT⟩ := lw.2.1 g (.inl rfl)
  have w841755 := hM g r M c' 𝒯 w113447
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (w529675 g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 g r M) = q := ⟨_, rfl⟩
  have w191004 := (w497977.const 2).mul w497977.v011996
  have w069785 := (w497977.const (C + 1)).mul w191004
  have pE := w191004.add ((w069785.mul w191004).mul (w497977.const r))
  have w153357 := (w497977.const q₀).mul ((w497977.const q₀).mul (pE.pow q))
  have w518100 := (((w497977.const 2).mul pE).add (w497977.const 1)).mul ((w497977.const 1).add (w069785.mul (w497977.const r)))
  have w462872 := ((w191004.mul (w153357.mul ((w497977.const m).mul w518100))).add pE).add (w497977.const 2)
  obtain ⟨e, he⟩ := (w497977.const (M + 1)).add ((w153357.add (w497977.const 1)).mul (w462872.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := w764360 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, w780697⟩, w991243⟩ := w841755.off T hy.1
  have w511153 := fun O p => w035524 (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 w780697) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top w511153
  generalize (C + 1) * (2 * a) = N₀ at top w511153
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have w579066 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w247127 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w187560 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  have w783849 := w552000 y
  obtain ⟨H, hb, hH⟩ := w126813 y
  have w617143 : w642562.w882505 M ^ (8 * M ^ 2) = 1 := w810138.w527224.R.w145105 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : w529675 g M) (o : w247873 g r M → ℕ), (∀ x, o x ≤ E) →
      w654877 k (w678882 (fun x => y (x, none, c₀)) w733006 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o w774227
    by_cases ex : ∃ O, w678882 (fun x => y (x, none, c₀)) w733006 C N₀ c₁ o O
    swap
    · exact w883993 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, w012489, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have w977481 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : w228282.co M T (none, c₀) ≠ 0 := fun e => w977481 (by rw [← hz, hy.2.2, w022064, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : w300491 r) ∈ w821985 ℂ (w941953 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := w811916 l w747348 M w318180 hy.1 hS
    have w₁ := (((l.w556812 g r).2.2 T hy.1).2.2.2.2.2 _ w318180).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + v394629 g _ = T₁ at sh w₁
    replace sh : ∀ x, w228282.co M T₁ x = w228282.co M T x * z ^ (N₀ * w733006 x.1) := fun x => by
      have e : w443216 1 x.1 = w733006 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [w443216, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, w633832, e, w810138.ex]
      nth_rewrite 2 [← exp_log w977481]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : w228282.co M T₁ (none, c₀) = w228282.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : w703009 M T₁ k fun i => y i * z ^ (N₀ * w733006 i.1.1) / z ^ (N₀ * w733006 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [w022064, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, w022064]⟩
    obtain ⟨u, hu⟩ : ∃ u : w247873 g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * w733006 x.1) = u x := ⟨_, fun _ => rfl⟩
    have w986091 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have w916319 : ∀ x, w228282.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have w012213 : ∀ x, (u x : ℂ) = F.v343061 (w228282.co M) (none, c₀) T₁ x := fun x => by
      rw [F.v343061, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, w022064]
    have bu : ∀ x, w448691 H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : w448691 H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have w188202 : ∀ x, w448691 H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have w804524 : ∀ x, w448691 H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).v964276 ((w986091 ▸ bu _ : w448691 H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := w774227 x; have := w774227 (none, c₁); omega))
    obtain ⟨ξ, yz, w884323, -, -, w619415, w090252, w661104, w170230, w264725⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : w588642 I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [w884323],
      fun x => ⟨by simp only [w619415, w012213], by simp only [w090252, w012213]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [w986091] using z0, w012489, fun x => (w774227 x).trans (by omega), by rw [yz, w619415, w986091], fun x => by rw [w619415, w090252],
        fun x h => by simpa [w619415] using h, fun x h => ⟨by rw [w619415, yz, w661104, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, w916319 _ (Finset.prod_ne_zero_iff.1 w780697 x h)⟩⟩, fun o => (w991243 o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, w916319 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [w661104, w170230]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have w277002 := (w188202 (none, c₁)).v156897 (y := 0) Height.logHeight₁_zero W
    refine w322135 ((hC I c₀ _ T₁ T₁ (w941953 r) k ξ hat his (by rwa [yz]) w318180 rfl).resolve_left
      fun o => nd (w383961 w123711 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (w264725 (w448691 H · W) (w986091 ▸ w188202 _) (w277002.v156897 (w810138.w527224.w456837.w614157 w533896 (Subtype.ext w617143)) _) w277002 w277002 w188202 w188202 w804524
          fun x => (w804524 x).v308409)) (Nat.cast_nonneg _)) _)
    rintro O ⟨w910977, -, -, -, -, π, w837908, w553975, w382937, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have w586492 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => w837908 (Subtype.ext e)
    have w438876 : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := w986091 ▸ ord _ (w986091 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' w553975.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow w012489.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, w438876, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ w586492)
    refine ⟨w264725 (fun x => (x : ℂ) ∈ O) (w986091 ▸ mem _) ((O.valuation_le_one_iff _).1 (w810138.w527224.w456837.w536944 O w533896 w617143).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, w438876]; exact pow_lt_one' w553975 w012489.ne',
      fun O' e p j pp w728383 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := w118672 e
    obtain ⟨N, s', w456038, w475049, w303567, w824431⟩ := h2 g r M lw c₀ T₁ k _ (w941953 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) w318180 pp (by omega)
      (by rw [map_mul, w362644 e w910977, vp, one_mul]) π.2 (fun e => w837908 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 w553975)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (w382937 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using w438876))
      fun h => by have := Nat.le_of_dvd w012489 h; have := w774227 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', w456038, w475049, w303567, fun a η D i _ => w824431 a η D i⟩
  have f1 := w720554 wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases w253539 : y i = 0
      · exact w883993 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 w253539
      · exact w322135 ((wt k).2.2.1 (y i) (2 * a) w253539 (by omega)) (fun O h => h.2) le_rfl
  have f2 := w720554 wt _ _ fun c₀ => w720554 wt _ _ fun c₁ => w720554 wt _ _ fun o : w247873 g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine w322135 (w359202 wt ((wt k).2.1 M M0) (w359202 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact w511153 O p pp vp v h fun i w253539 π w553975 => not_le.1 fun le => hn ⟨i, w253539, π, w553975, le⟩
  · have := w671204 (n := n) (w := m * W) (P := P) w783849 A2 a1 (by omega)
    have := Real.log_le_self w187560
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left w783849 (by positivity) (by push_cast; linarith)
    linarith
end w228282.w642562.w172155
