import P.M18722
import P.M94749
import P.M27288
import P.M42173
import P.M51227

namespace w595962

open MvPolynomial Height v834990 w974679 Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem w585458 (common : w400591 p) {κ : Type} (φ : κ → ι) :
    w400591 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem w929256 [Finite ι] [Nonempty σ] (common : w400591 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (w799957 : ∀ m, v760179 i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (w399135 f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (w399135 f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, w828684, hQ, w573381⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    w396139 (w585458 common φ) (Classical.arbitrary σ) free _ Q w828684
    hQ w573381
  obtain ⟨v, v1, v2, v3, w490815⟩ := w725685 i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (w799957 m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [w399135, φ] using dense (w399135 f b ρ) (w534223 b ρ)
        (fun m => by simpa [w399135, φ] using hρ m) a) hR hw hs
  have e : map i (w399135 f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [w399135, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using w490815⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, w574179 hb]
    exact v2

private theorem w940291 (common : w400591 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (w799957 : ∀ m, v760179 i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    w974679.v527894 r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra w828684
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((w799957 m).w712243 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => w828684 ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! w713276
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine w011285.w234218 (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := w713276 y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem w136207 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w313156.w299671 e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : w400591 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, w368697 (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (w799957 : ∀ m, v760179 i (x m) (p (t m)))
    (dense : ∀ j ≤ w987445 e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (w938749 : ∀ m π, v760179 i π (w368697 (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ w695650 n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (w987445 e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := w445927 T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ w288486 w468430 w099963 w353073 using w929256 common free dependent w799957
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have w462571 : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have w512847 : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι w462571
  have w742647 := Nat.mul_le_mul_left r hι
  have key := w053969 (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := w960936 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => w151438 (by omega) b) μ₀
    (fun y hy => ?_) (w940291 (D := D - 1) common free w799957
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (w534223 b (ρ b)).pderiv) w468430 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((v834990.w888541 ρ w099963).trans (Finset.sum_le_sum fun b _ =>
        w353073 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast w462571
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 w512847) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [w987445, w695650]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [w769981]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (w399135 f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (w399135 f b (ρ b))) ≠ 0 :=
      ⟨((w799957 m).w712243 (w534223 b (ρ b))).1 (w288486 b _), hs b hb⟩
    refine ⟨w112724 h1, low m, fun v w573381 => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine w938749 m _ ?_
    obtain ⟨κ, hκ, hp⟩ := w799957 m
    have h2 := w248517 i hκ h1 w573381 (T (t m)) fun b _ j => by
      rw [← hp, ← v639402]
      exact kernel D _ ((w534223 b (ρ b)).map _) (w288486 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end w595962

section

open w403962 w403962.w864268 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Module

open Polynomial IntermediateField in
private theorem w360389 (F : w982096) [NumberField F] :
    ∃ (L : w982096) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ w456366)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet w456366))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ w456366)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet w456366), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ w456366)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : w982096} [NumberField K] {A : w667230 K} {e : w456366 →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : w340506 (Fin g) →+ w552837.w967473 A e}

theorem w097010 (t : w552837.w567798 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • w099752 l) = 0) (N₀ : N ≠ 0) (w376869 : 8 ∣ N) :
    ∃ (L : w982096) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        w221534 a →
        w552837.w615280 A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ v779970 N Ω ((N : ℝ) • a) = t • v779970 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, π, w774495, rfl, hπ⟩ := w552837.w244067 t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := w693972 w600479 A T₀
  obtain ⟨L₁, _, le₁, w273849, w816915⟩ := w814108.w235671
    (DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 A))
      fin (w600479 _ A _ T₀).2.le (w309365 fin)
  obtain ⟨L₂, _, le₂, root, w468718, -⟩ :=
    w814108.w512005 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← w262027,
      w205253 (t      := 0) 1 (by push_cast; ring), w922061]))
  obtain ⟨L, _, _, w514597, w982306⟩ := w360389 L₂
  rw [t.dim] at w273849
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans w514597), w982306.trans (Nat.factorial_le
    (w468718.trans (Nat.mul_le_mul_right _ w273849))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := w220579 e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (w514597 m)))
  have inj := w973172 A (i := algebraMap K w456366) e rfl
  have act (Q : w316265 A) :
    w552837.w615280 A hσ (w765524.w560990 A e rfl Q) = w765524.w560990 A e rfl (γ • Q) :=
    (w552837.w432014 rfl _ _ (w851199 hσ) Q).trans
      (w552837.w432014 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : w316265 A) (h : n • Q = 0) : γ • Q = Q :=
    (w816915 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ w429632 _) : π (k • a) = 0 :=
    inj ((w467943.1 (w377045.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, w457948, law⟩ := (w774495.w554820 k₀ zero).w451279
  obtain ⟨a, rfl⟩ := w877994 r
  obtain ⟨n, n₀, q⟩ := w123647 a
  obtain ⟨U, ⟨-, u₁⟩, w188269⟩ :=
    law γ (w774495.w472529 k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((w376869.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace w188269 : ∀ a, (4 * N ^ 2 * n) • a ∈ w429632 _ → γ • π a = π (U a) :=
    fun a h => w188269 a h ()
  have w178655 := X.w691979.w178655 2 le_rfl
  have up {m n : ℕ} {a : w882018 (Fin g)} (d : m ∣ n) (h : m • a ∈ w429632 _) :
    n • a ∈ w429632 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ w429632 _) : U a - a ∈ w429632 _ :=
    w774495.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← w188269 a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (w229436 w457948 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    w456002 m X.Ω (w940000 a) b = c * e (w880829 m ε θ a b) := by
    rw [← w382175, w880829, w880829, map_mul, w457948.ex, w457948.w456816,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (w456002 N X.Ω (w940000 a) b) = σ c / c * w456002 N X.Ω
    (w940000 (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      w149068 w178655 N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (w664965 N₀ b)
    have w477336 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (w664965 N₀ b)
    have w342685 : (4 * N ^ 2 * n) • N • a ∈ w429632 _ := by rw [smul_comm]; exact nsmul_mem q N
    have w855738 := (w280147 s one_ne_zero).w443008 (N • U a + w560311 b) y y₁
    beta_reduce at w855738
    rw [w457948.w456816, w457948.w456816, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at w855738
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      w880829, w880829, map_mul γ.1,
      (u₁ _ w477336).2 _ w342685, (u₁ _ (by rw [smul_add]; exact add_mem w342685 w477336)).1, map_add, map_nsmul, y₂,
        ← add_assoc, w855738,
      ← mul_assoc, ← w178655.add, ← mul_one (ε (w126535 (w560311 b) _)), ← y₃,
        ← w178655.add]
    congr 4
    simp only [w126535, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := w467943.1 (t.ker.1 (show j (w940000 (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, w188269 a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.w864661 (even_iff_two_dvd.2 (.trans (by
    decide) w376869))] at key
  refine ⟨σ c / c * w244397 (N ^ 2 * w040172 a' (w099752 l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, w944069 s, w944069 s,
    smul_eq_mul, mul_assoc]
  exact key b

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : v748001 g k C Γ)

theorem v748001.w666821 {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : v748001 g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : w340506 (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : w340506 (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.w499241,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [w896139, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • w099752 l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, w499379, period, law⟩ := X.conjugate σ
    refine ⟨F, w499379, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem v748001.w517974 {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (w635763 X.Ω a)) :
    (∀ z, u z = 0 → z ∈ v610481 X.Ω) ∧ ∀ z ∈ v610481 X.Ω, k • u z = 0 := by
  have w032781 (m : v589840 g → ℤ) :
      w635763 X.Ω (w099752 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, w635763]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.w499241.w643088
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (w032781 (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (w032781 m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem v748001.w732711 (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.v414582 b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : w244397 (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← w262027, w205253 (t := 0) 1 (by push_cast; field_simp; ring),
      w922061]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * w071700 M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.w108757 M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨w244397 (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : w982096} [NumberField K] {A : w440208 K} {e : w456366 →+* ℂ}
    {F : w683817 A e g}
  {X : v748001 g k (w511088 A (e.comp (algebraMap K w456366))) (w523151 (e '' K))}

omit [NumberField K] in
private theorem w683817.v372544.w575454 (c : F.v372544 X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset w456366,
    ∀ σ : w523151 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    w309365 (s := {P | N • P = 0})
    (w693972 w600479 (w552837.w209709 A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.w838677 N₀ hy
  obtain ⟨γ, hγ⟩ := w746667 e σ.1
  let s : w115993 K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.w683870 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem w683817.v372544.w452641 (c : F.v372544 X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.v149832 M B ω ∧ ∀ b, X.w773997 M B (κ • X.v414582 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.v414582 b x) = κ * X.v414582 b x := by
  obtain ⟨S, hS⟩ := c.w575454 (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.w517974 (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (u := F.exp) F.dim_eq
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ X.w499241 hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have w457948 := eq ▸ Y.w457948
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (w807244 X.w499241 even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.w199899 M₀ d w457948 n₀ b (x := x) m₀
  have fin := X.w732711 M₀ d (w071700 M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (w071700 M X.Ω b₀)⁻¹ * X.v414582 b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (w071700 M X.Ω b₀)⁻¹ * X.v414582 b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    w589780 (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (w071700 M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end w595962

end
