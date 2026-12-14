import P.M35171

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {n l : ℕ} [Fact l.Prime] {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} {R : w878481 C k y} {σ : w239167 k}

theorem w058720 {g : w427199 n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖) (j : ℕ) : ‖g ^ l ^ j - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p := ih.trans (pow_le_of_le_one w575353.le v385814.le j.succ_ne_zero)
    obtain ⟨c, d, e⟩ := w919658 (p.trans v385814.le) l
    rw [add_sub_cancel] at e
    rw [pow_succ l, pow_mul, e, add_assoc, add_sub_cancel_left, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ_[l]]
    exact w550453 ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left ih w575353.le))
      ((norm_mul_le _ _).trans (mul_le_mul (d.trans p) ih (norm_nonneg _) w575353.le))
theorem w900923 {P N j : ℕ} (h : σ ∈ B.K R P) (o : 0 < N) (d : N ∣ P ^ j) : σ ^ N ∈ B.K R N := fun l _ => by
  obtain ⟨i, m, a, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.ne' l (Fact.out : l.Prime).ne_one
  rw [map_one, Nat.cast_mul, norm_mul, w873529 a, mul_one, Nat.cast_pow, norm_pow, w791763 (by positivity)]
  rcases i with _ | i
  · exact w312257 (w596272 (B.w488808 R l _)).1 v551004
  · have := (w058720 (((w791763 (norm_nonneg _)).1 (map_one (R.ϱ l) ▸ h l)).trans (w910721 ((Fact.out : l.Prime).dvd_of_dvd_pow
      (((dvd_pow_self l i.succ_ne_zero).mul_right _).trans d)))) (i + 1)).trans (pow_le_pow_of_le_one w575353.le v385814.le (Nat.le_succ _))
    rw [map_pow, pow_mul]
    exact (w953290 (this.trans (pow_le_one₀ w575353.le v385814.le)) m).trans this
theorem v999886 {u} {g : w427199 D.n ℚ_[l]} (m : C.w180751 σ.1 y y u) (h : w977758 u g) : g = R.ϱ l σ :=
  tendsto_nhds_unique h (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [norm_sub_rev, show (u (l ^ j)).map Int.cast = v734540 (w277309 (u (l ^ j))) from (w743660 _).symm]
    exact ((w791763 (norm_nonneg _)).1 ((R.lim σ u m l).2 _ (pow_pos (Fact.out : l.Prime).pos j))).trans (w726870 dvd_rfl)) w022064))
theorem v989340 {V : w579530 n ℚ_[l]} {A : w427199 n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := Submodule.map_le_iff_le_comap.2 s
  obtain ⟨E, hE⟩ : ∃ E : V.map A.mulVecLin ≃ₗ[ℚ_[l]] V.map A.mulVecLin, ∀ x, (E x).1 = A *ᵥ x.1 := ⟨.ofInjectiveEndo
    (A.mulVecLin.restrict fun x m => ⟨x, le m, rfl⟩) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, x, m, rfl⟩ e; exact Subtype.ext (h x m (congrArg Subtype.val e)))), fun _ => rfl⟩
  let Z := (E.symm.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ A.mulVecLin.restrict (p := V) fun x m => ⟨x, m, rfl⟩).toContinuousLinearMap
  refine ⟨max 1 ‖Z‖, le_max_left _ _, fun x m => ⟨Z ⟨x, m⟩, le (Subtype.mem _), (Z.le_opNorm ⟨x, m⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩⟩
  rw [mulVec_sub, ← hE, ← hE, sub_eq_zero]
  exact (congrArg Subtype.val ((congrArg E (E.apply_symm_apply _)).trans (E.apply_symm_apply ⟨_, x, m, rfl⟩))).symm
variable (R) in
def w486039 (U : w508236 D.n) (t : w295602 D.n ℤ) (e : w427199 D.n ℂ) (K : w870640) (𝔰 : w579530 D.n ℂ) (N : ℕ) (s : w239167 k) (ω : w427199 D.n ℂ) : Prop :=
  ∀ p (v : w793557 p) (σ : w239167 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → w346609 C y U t v E x w 𝔱 δ₀ → v080436 p M → N ∣ M →
    w939421 D.L e (w871141 (w277309 (w M).1))⁻¹ ∧ ∃ τ ∈ w239167 K, ∃ g ∈ w300119 D.L e, w880135 D.L e 𝔰 (w368920 e 𝔱) τ ω ((w871141 (w277309 (w M).1))⁻¹ * g * 1)
theorem v122109 (w731930 : w140276) (ap : w394847) (w300016 : w637285) (w408590 : v512523) (w265582 : w413910) (w902116 : w802107) (st : w775030) (ta : w878625) (sl : w792789) {U t B₀ e 𝔰 ω} {K K' : w870640}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, w827376 x ∈ v056009 l C k y) (G : w997872 D y U t B₀) (w093127 : w202300 D (v657442 D U)) (F : w107230 D U e) (w032096 : w661643 D.L e 𝔰)
    (m : ω ∈ w247045 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (w219224 : K ≤ K') (eK : ∀ i j, e i j ∈ K') (w821985 : ∀ ν ∈ v728589 D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (w228715 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (w239167 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, w486039 R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨w942729, -, -, sc, w510753, -⟩ := (st D U y G.w336717.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, w361065, w797567, w193343, w685942, m₀, z₀, g₀, i₀, t₀⟩ := (w731930 D.n).choose_spec D.L e 𝔰 (w084195 D.mem) w942729 w032096 ω m K' r fd w228715 eK w821985
  obtain ⟨a, w173738, m₁, z₁⟩ : ∃ a : w295602 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ w361065 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ w361065 := by
    obtain ⟨j, hj⟩ := (v952861 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, w152959 (κ := ν.κ) _ a₀ ▸ w361065.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [w152959, w758509, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ w702372))
  choose e' he using fun i j => w193343 _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, w575652⟩ : ∃ V : w579530 D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← v225854]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have w119351 : ∀ b, π *ᵥ b ∈ V := fun b => by rw [w575652, v225854, mulVec_mulVec, w942729.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [w575652, Lie.w059037, w601897, mulVec_mulVec, ← w942729.2.2.1 _ ((w575652 a).1 p), ← mulVec_mulVec, (w575652 b).1 q]
  have A₀ := w823837 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have w828161 : a ∈ V := by rw [w575652, ← e₀]; exact w795882 A₀ ((w032096.1 _).1 p₀).1
  have w596686 : ∀ b ∈ V ⊓ w595371 D.L a, ν.κ ∘ b ∈ w361065 := fun b q => z₁ _ ((w575652 b).1 q.1) ((w601897 _ _).symm.trans (w450000.2 q.2))
  obtain ⟨β, w747348, hβ⟩ := v989340 (sV a w828161) fun x p q => by
    have i := w336408 A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (w615437 A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, w795882 i ((w575652 x).1 p), w601897, w341145 i ((w575652 a).1 w828161) ((w575652 x).1 p), j]
    have := w145443 (w032096.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a w828161 x p), w450000.2 q, mulVec_zero])
    exact w450000.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, w382937, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, w435135 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.w638625 (B := ℂ) (w414286 (U := U) (fun b q => ?_) (w510753.ge ⟨_, (w575652 a).1 w828161⟩))
    rw [← w433707 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (w449900 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, w112488, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, v225854, B.w154936, mulVec_mulVec, hz, smul_mulVec, ← v225854]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, w183225.2 f⟩,
      v999886 (R := R) (σ := ⟨ρ, w183225.2 f⟩) mk lm ▸ w112488⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, w797567, fun G₀ w899098 => ?_⟩
  have := w575353 (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.w488808 R l) w899098 x₀ w382937 (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, w630743, w367541⟩ := ((v952861 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M w743629 cn h lv w069117 => ?_⟩
  obtain ⟨W, -, w187560, -, w392929, w705478⟩ := v807956 w265582 st w902116 R G w093127 F w743629 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans w069117) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.w336717.1.1 F T le
  obtain ⟨a', c, w112488, c0, w206491⟩ := hs _ (B.w488808 R l σ) fun i i' => ((B.w873735.2 cn l i i').trans (w726870 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := w300016 _ D.L l ⟨_, D.mem⟩ V β a w828161 _ (w119351 a') sV w747348 w173738 (fun b q b' q' => w450000.1 (by
    obtain ⟨u, u1, w780697⟩ := t₀.1.ge (w596686 b q)
    obtain ⟨u', w991243, u4⟩ := t₀.1.ge (w596686 b' q')
    refine (w601897 (κ := ν.κ) _ _).trans ?_
    rw [← w780697, ← u4]
    exact (w341145 A₀ ((w032096.1 _).1 u1).1 ((w032096.1 _).1 w991243).1).symm.trans (by rw [((w032096.1 _).1 w991243).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at w206491
    nlinarith [mul_le_mul_of_nonneg_left (A.w645121 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have w991681 := fun g (g1 : w403459 D.L V g) => w615930 (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    w600122 ν.κ b ▸ w942729.2.2.1 _ ((w575652 b).1 q)
  obtain ⟨x1, w838305⟩ := w705478 M lv
  have w990987 := w615437 w187560.1.1.1
  rw [← B.w154936 ν.κ]
  refine ⟨w336408 x1.w877789, τ, w183225.2 fun b q => let ⟨c, u⟩ := w193343 b (w219224 q); u ▸ w685942 c, _, mul_mem (mul_mem (x1.w857745 w408590 w187560 (norm_sub_rev W _ ▸
    w838305 ((pow_dvd_pow _ w367541).trans w069117))) ((w991681 g g1).w857745 w408590 (w991681 1 A.w720245) (A.w993821 g1))) i₀, ?_⟩
  convert w555416 w685942 w032096 ca' A₀ t₀ (w187560.v308409.mul (w991681 g g1)) (w414286 fun b q => ?_) using 1
  · rw [← w769529 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (w615437 x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, w990987.1, one_mulVec]⟩
  have u1 : a'' ∈ w076561 l 𝔱 := (w227655 T).le (w458773.2 (by
    have := w276812 w112488 (w392929 _ ((T.ker _).1.2 (w567354 _)))
    rw [w758509, smul_mulVec, smul_eq_zero_iff_right c0, ← w954675.w059037 w187560.1.1.2] at this
    rw [w605519, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 w187560.1.1.1).ne_zero this, neg_zero]))
  have w780697 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [v225854, v225854, mulVec_mulVec, mulVec_mulVec, w187560.w877789.2.1]
  have w991243 := fun b (q : b ∈ w076561 l 𝔱) => (ca'.1 _).1 ⟨_, w063050 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨w119351 (W *ᵥ w827376 b), w450000.1 ((w601897 (κ := ν.κ) _ _).trans (by
    rw [w780697, w780697]
    exact (w341145 w187560.w877789 (w991243 _ u1).1 (w991243 _ (w266660 q)).1).symm.trans ((congrArg _ ((w991243 _ (w266660 q)).2 _ ⟨_, w063050 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, w596686 c' i, ?_⟩
  rw [mulVecLin_apply, ← v225854, ← mulVec_mulVec, show g *ᵥ c' = _ from j', v225854, w780697, mulVec_mulVec, w769529 w187560.1.1.1, (w615437 w187560.w877789.1).2,
    one_mulVec, w433707]

theorem w938558 (w731930 : w722121 → w140276) (ap : w394847) (w300016 : w637285) (w408590 : v512523) (w083718 : w970650) (wf : v855993) (w265582 : w413910) (w902116 : w802107) (st : w775030) (ta : w878625) (sl : w792789)
    (S : w911996) : w951947 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ w919495 G e K G₀ F fd w899098 => ?_⟩
  by_cases h : ∃ p, ∃ v : w793557 p, ∃ E x w 𝔱 δ₀, w346609 (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, w032096, -, -, w772004, sF⟩ := sl D U y e 𝔱 _ z f d G.w336717.1.1 F T le
  have w942729 := ((st D U y G.w336717.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, w802905, w511153⟩, -⟩ := (wf D.n).choose_spec D.L e _ (w084195 D.mem) w942729 w032096
  haveI := (w397363 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (w239167 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, w486039 R U t e K (w368920 e 𝔱) N s ω := by
    clear w511153
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r w575353
      obtain ⟨l, lp, w797567, a⟩ := v122109 (R := R) (w731930 ch) ap w300016 w408590 w265582 w902116 st ta sl (rk D y k U w919495 G.w336717.1) G (ty D U y G.w336717.1).1 F w032096 (w802905 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (w772004 i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) w575353
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => w802905 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos w575353 lp.pos)
      have w828684 := Nat.mul_pos lp.pos P0
      refine ⟨l * P, w828684, (lp.coprime_iff_not_dvd.2 w797567).mul_left cp.coprime_mul_right_right, fun G₀ w899098 => ?_⟩
      obtain ⟨j, g, w894435, hg⟩ := a _ (Subgroup.index_inf_ne_zero w899098 (B.w957964 R w828684).1)
      obtain ⟨N, i, w225860, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero w899098 (B.w957964 R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left w225860)
      have p1 := zpow_mem (w900923 w894435.2 (Nat.pos_of_dvd_of_pos w225860 (pow_pos P0 i)) (w225860.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (w900923 w894435.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have w042049 : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (w225860.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem w894435.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv w069117 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans w069117)
        rw [w042049]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.w755441 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.w755441 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans w069117)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, w225860, s, ms, hs⟩ := a G₀ w899098
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos w225860 (pow_pos P0 j), fun p v σ E x w w123008 δ₀ q n c h => fin w083718 w942729 w032096 w511153 fun ω m =>
    ⟨w189272, hs ω m p v σ E x w w123008 δ₀ _ q (B.w873735.1 c) h (w043570 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end w581521.w248003.w172155
