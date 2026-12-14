import P.M83635

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 IsUltrametricDist Filter Topology
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302 Nat
open W (w748115 w039537 v699051)
open w692049 (w962158)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : w427199 n ℚ_[l]} {η : ℝ}
theorem w346673 (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((w110838 (w244725 (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem w860669 (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := w244725 (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (w962180 c _).trans_lt a
theorem w886072 {β : w427199 n ℚ} (d : β.det ≠ 0) (i : v083616 ℚ_[l] β * g = 1) : v083616 ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (v083616 _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem w479182 {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact v551004
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev w213904 (A : w427199 n ℚ_[l]) (s : ℚ_[l]) : w427199 n ℚ_[l] := IsNilpotent.exp (s • A)
theorem w958366 (h : IsNilpotent A) (s t : ℚ_[l]) : w213904 A s * w213904 A t = w213904 A (s + t) := by
  rw [w213904, w213904, w213904, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem w287139 : w213904 A 0 = 1 := by rw [w213904, zero_smul, IsNilpotent.exp_zero]
theorem w313267 (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → w213904 A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖w213904 A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖w213904 A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, w213904 A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [w213904, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have w130284 : Continuous (w213904 A) := by
    rw [show w213904 A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, w228715, b⟩ := Metric.continuousAt_iff.1 (w130284.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (v952861 (l := l) 1 w228715)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (w695490.v596482 (l := l))
  have l1 := (w695490.v596482 (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← w287139 (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem w623496 (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (w575353 (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [w687699, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B w702372), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : w063846} {M : ℕ} {ε : w427199 D.n ℚ_[l]}
theorem w800779 {g} (h : g ∈ (v482476 l D M).topologicalClosure) {O : Set (w427199 D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ w265173 D l M, v083616 ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem w131579 {g} (h : ∀ η > 0, ∃ α ∈ w265173 D l M, w625294 η (v734540 α) g) : g ∈ (v482476 l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (w015743 e).2 d⟩
theorem w900963 (w236842 : w240050.w980100.w912355) (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w597550 : w102596 D) (M0 : 0 < M) (c : M.Coprime l) {h : w295602 D.n ℚ_[l]}
    (t : v817048 D.L h = ⊤) : ∃ lam ∈ (v482476 l D M).topologicalClosure, ∃ w952561 e, 0 < e ∧ lam * w952561 = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := w541783.w955998 D l (D.w499190 (3 * M)) (w590302.w912113 (dvd_mul_right 3 M)) (w907363 w236842 w597550 (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.v298013 D.L g → ‖g - 1‖ < min η 1 → g ∈ (v482476 l D M).topologicalClosure := fun g a d => w131579 fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((w015743 e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, w573008 w695490.v023688 (w590302.w912113 (dvd_mul_left M 3) m), d'⟩
  have w570428 : ∀ g, Lie.v298013 D.L g → w625294 (min η 1) g 1 → ∃ g' ∈ (v482476 l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := w860669 (min_le_right _ _) ((w015743 e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), w954675.v308409 a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := v675756 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := w026410 t (w702372 (l := l))
  obtain ⟨s', -, hs'⟩ := w026410 t (inv_ne_zero (w702372 (l := l)))
  have i : s * s' = 1 := w582071 t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ w702372, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, w271445, -, w691979, w661122, w269440, w080424, e1, -⟩ := w232697 w293067 w079641 D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (w450790 t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', w998745, w136914⟩ := w570428 v w691979 w269440
  obtain ⟨w', w429097, w507647⟩ := w570428 w w661122 w080424
  have := mul_mem w998745 (mul_mem (mul_mem (show v734540 τ ∈ (v482476 l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v w691979 ((w015743 e').2 w269440))) w429097)
  rw [e1, mul_assoc _ w, w507647, mul_one, ← mul_assoc, mul_eq_one_comm.1 w136914, one_mul] at this
  refine ⟨_, this, s' ^ j, j, w271445, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 w271445
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (w537118 : E.w416950) (w597550 : w102596 D) (o : w695490.v364617 D M ε) (M0 : 0 < M) (w894543 : 3 ∣ M * l) {Z : w295602 D.n ℚ_[l]} {lam w952561}
    (cl : lam ∈ (v482476 l D M).topologicalClosure) (i : lam * w952561 = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ w627390 D M ε, ∃ A : Finset (w427199 D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ w265173 D l M ∧ w962158 (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        v083616 _ β = κ * (w213904 (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → v083616 _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ w265173 D l M, ‖s‖ ≤ l ^ B → w625294 1 (v734540 α * w213904 (ad D.L _ Z) s) 1 → ∃ γ ∈ D.w499190 3, ∃ β ∈ A, α * α₀ = w692049.w277309 γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, w694113⟩ := w313267 nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖w952561‖) (w695490.v596482 (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have w070244 : ∀ s, w213904 (ad D.L _ Z) s * w213904 (ad D.L _ Z) (-s) = 1 := fun s => by rw [w958366 nil, add_neg_cancel, w287139]
  have ei' := fun s => mul_eq_one_comm.1 (w070244 s)
  have w525859 := pow_mem cl (2 * D.n * B)
  have w182529 := pow_mul_pow_eq_one (2 * D.n * B) i
  have w746135 := fun v u => w786718 (f v u).1 (2 * D.n * B)
  have w038407 := w479182 (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have w018689 := w479182 (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at w525859 w182529 w746135 w038407
  generalize w952561 ^ (2 * D.n * B) = Λ' at w182529 w018689
  have w902915 : ∀ a g b : w427199 D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := w800779 w525859 ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => w902915 (w213904 (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * w213904 (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, w182529, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β w747348 w583709 using fun s => w800779 (w131579 (w758509 (L := D.L) (-s) Z ▸ w537118 D l M (-s • Z) w597550 M0 o.w073250 (w758509 (L := D.L) (-s) Z ▸
    nil.smul _))) (w902915 1 _ (w213904 (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 w583709
  have w236842 : ∀ x y : w427199 D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (w695490.v596482 (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right w695490.v023688 (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (v023688 _))
    rw [Nat.cast_zero, zero_div, neg_zero, w287139, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := w860669 p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (w746135 _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : v083616 _ α₀ * Λ' * (1 - ε) = (1 - ε) * v083616 _ α₀ := by
      rw [o.w067924 a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 w182529, one_mul]))
    have e' : κ' * _ * v083616 ℚ_[l] α₀⁻¹ = κ' * _ * v083616 ℚ_[l] α₀⁻¹ := congrArg (κ' * · * v083616 ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (w695490.w177809 o.pl).2 ⟨a1, (congrArg norm e).ge.trans (w217714 q (w695490.w603843 o.pl)), (congrArg norm e').trans_le (w217714 q' (w695490.w603843 o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have w582664 : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have w183657 := w346673 p1 (w583709 (j / l ^ B)) (a2 j u')
    have m := w695490.w492209 (w747348 (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at w582664 w183657 m
    obtain ⟨κ', w403562, q, q', -⟩ := w860669 p1 w183657
    have e : v083616 _ (β s * α₀) = v083616 _ (β s) * w213904 (ad D.L ℚ_[l] Z) s * (w213904 (ad D.L ℚ_[l] Z) (-s) * v083616 _ α₀ * (Λ' * w213904 (ad D.L _ Z) s)) * (w213904 (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (w213904 (ad D.L ℚ_[l] Z) s), w070244, one_mul, mul_eq_one_comm.1 w182529, mul_one]
    refine ⟨m, (w695490.w039603 m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le w582664, w183657, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, w746135 v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (w110838 q _).trans ((norm_mul_le _ _).trans (w236842 _ _ (w694113 B _ ((norm_neg s).trans_le w582664)) w038407))
    · rw [w886072 (g := Λ' * w213904 (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, w182529, one_mul, ← mul_assoc (w213904 (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, w403562])]
      exact (w962180 q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (w236842 _ _ (w694113 B _ w582664) w018689)))
  · obtain ⟨j, w630743, w367541⟩ := w623496 B c v
    obtain ⟨κ', w403562, -, -, q⟩ := w860669 le_rfl ((w583709 (j / l ^ B)).trans_le p1)
    have d := (w747348 (j / l ^ B)).2.1.choose_spec.2.1
    have := w346673 le_rfl (w346673 le_rfl ((w015743 one_pos).2 w) (e2 _ w367541)) q
    rw [mul_assoc (v734540 α), w958366 nil, add_sub_cancel, mul_assoc, ← w886072 d ((mul_assoc _ _ _).symm.trans w403562)] at this
    obtain ⟨γ, g1, g2⟩ := (w695490.w740284 (a := 1) o.w073250 (w695490.w492209 u (w695490.w203602 (w747348 (j / l ^ B))))).1 ((w968726 (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (w015743 one_pos).1 this a b)
    refine ⟨γ, w590302.w912113 (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ w630743, ?_⟩
    rw [show w692049.w277309 γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end w581521.E7
