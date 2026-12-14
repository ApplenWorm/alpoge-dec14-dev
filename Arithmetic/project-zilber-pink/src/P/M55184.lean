import P.M39542
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w819348 (η : v574918 g) (j : Fin r) : v504839 η (.inr (Fin.natAdd g j)) = 0 := by simp [v504839, w694113]
theorem w950994 {L : ℕ} {a : v574918 (g + r)} (h : w433119 L a) (k : ℤ) (η : v574918 g) : w720778 L ((4 : ℤ) • a + k • v504839 η) :=
  ⟨a, h, fun j => by simp [w819348]⟩
theorem w550403 {L : ℕ} {a : v460876 (g + r) ℤ} (h : v139598 L a) (x : v574918 (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem w934496 (hA : w360912) (lw : Lw g M) {γ : w467740 (g + r)} (h : v568754 M γ) {L : ℕ} {x : v574918 (g + r)} :
    w720778 L (γ.1 *ᵥ x) ↔ w720778 L x := by
  have := (hA g r M lw (fun _ => ⟨0, w651982 lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [w720778, w550403 this]
theorem w661513 {l : ℕ} (q : ℕ) {a : v574918 (g + r)} (h : w720778 l a) : w720778 (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem w403325 (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : w529675 g M) (T : w300491 (g + r)) (a : v574918 (g + r)) :
    w204465 (l * q) c₀ T ((q : ℤ) • a) = w204465 l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [w204465, w204465]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem w172774 : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem w766593 (hA : w360912) (lw : Lw g M) {L : ℕ} {𝓗 : v460876 (g + r) ℤ → Prop} (ω z : E) {U U' : v574918 (g + r) → F}
    {V V' : v574918 (g + r) → F'} (hU : ∀ x, w720778 L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : w642718 g r M} (p : v747052 L 𝓗 (ι ω) (ι z) U U' O t) : v747052 L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := w172774 ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, w747348, w583709⟩ := (hU _ ((w934496 hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← w747348, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← w583709, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, w747348, w583709⟩ := (hU _ (w950994 ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← w747348, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← w583709, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : v460876 G ℤ}
theorem w999440 : w249114 l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ w994896.w687699 l x = (s : ZMod l) • w994896.w687699 l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => w994896.w545402.trans (by rw [w994896.w105036])
theorem w235943 : w249114 l b x x := w999440.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem w196882 (h : w249114 l b x y) (h' : w249114 l b y z) : w249114 l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := w999440.1 h
  obtain ⟨s', w747348, w583709, w462446⟩ := w999440.1 h'
  exact w999440.2 ⟨s * s', a1.mul_left w747348, fun e => by rw [a2 e, w583709 e, mul_one], by rw [a3, w462446, smul_smul, Int.cast_mul]⟩
theorem w910106 (h : w249114 l b x y) : w249114 l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := w999440.1 h
  cases b
  · refine w999440.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact w999440.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem w426000 (h : w249114 l b x y) (A B : v460876 G ℤ) : w249114 l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := w999440.1 h
  exact w999440.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem w863105 {L : ℕ} {𝔲 : Sub r} {T T' : w300491 (g + r)} {t : w642718 g r M} (a b : v460876 (g + r) ℤ) (h : w249114 L t.isLeft a b)
    (p : v549765 L 𝔲 T T' t b) : v549765 L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := w999440.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, w747348, w583709⟩ := p A hA <;> replace w583709 := w994896.w545402.1 w583709
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, w747348, w994896.w545402.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, w994896.w545402.2 ?_⟩
    · rw [show v886128 (s • B) = (s : ℚ) • v886128 B by
        ext i j; simp only [v886128, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ w747348
    · rw [w994896.w105036, ← w583709]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem w630028 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* w467740 (g + r)) (t : w642718 g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    w691979 ρ κ R (x * γ) t = A * w691979 ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [w691979, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [w691979, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem w056786 {Γ : Type} [Group Γ] {K c : ℕ} {lam w952561 : Γ → Prop} (h : w046834 K c lam) (d : Γ)
    (e : ∀ γ, w952561 γ → lam (γ * d)) : w046834 K c w952561 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem w313964 {w275744 : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ w275744) : w275744.totalDegree ≤ (v132272 w275744).totalDegree := by
  have : MvPolynomial.X 0 * w275744 = MvPolynomial.rename (finSuccEquiv n).symm (v132272 w275744) := by
    rw [v132272, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left w275744 (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem w404916 {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : w300491 (g + r)} {t : w642718 g r M} (h : v426013 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    v426013 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : w611616 g r M m} {c₀ : w529675 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem w856629 {c Y Y' : ℕ} {w275744 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (w467740 (w354531 g r))}
    {ρ : Bool → Γ →* w467740 (g + r)} (h : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (hY : Y ≤ Y') : w351293 I c₀ T ξ c Y' w275744 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with w321856 := { h.w321856 with
    size := ⟨h.w321856.size.1.trans hR, h.w321856.size.2.trans (Real.exp_le_exp.2 hR)⟩
    w312549 := fun w => let ⟨A, a, b⟩ := h.w321856.w312549 w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    w365333 := fun Z w512847 p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.w321856.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.w321856.w365333 Z w512847 p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, w747348, w583709⟩ := a3 j
      ⟨α, w747348, fun x y => (w583709 x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : w892023 g r 𝕃)
def w503246 (c₀ : w529675 g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[v436134 T] 𝕃) (q : v996760 (w354531 g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = w977481 (2 * l) k) ∧
    ∀ j a, w720778 l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = w204465 l c₀ (w210497 j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[v436134 T] 𝕃} {l : ℕ} {q q' : v996760 (w354531 g r) (Fin m)}
theorem w684680 {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : w265173 G c₀ e l T ξ (fun a => G.j (σ a)) p) : w503246 G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem w705740 {k : ℕ} (ok : G.v364617 I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : w503246 G c₀ ξ (l * k) σ q) : w503246 G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨w747348, w583709⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have w450000 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : w977481 (2 * (l * k)) (k ^ 2 * i) = w977481 (2 * l) i := by
      rw [w977481, w977481]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ w450000)]
    rw [G.j.injective ((a1 i).trans ((w747348 _).trans e).symm), h.2.1, e]
  · rw [← w403325 l hk.pos, ← h.2.2 j _ (w661513 k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((w583709 _).1.trans (w403325 l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((w583709 _).2.trans (w403325 l hk.pos _ _ a)).symm)]
theorem w803689 (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem w717969 (j : Bool) {a : v574918 (g + r)} (h : w720778 l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem w768150 (h : w503246 G c₀ ξ l σ q) (h' : w503246 G c₀ ξ l σ' q') : v163401 (G.K l T ξ) σ = v163401 (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, w720778 l a → w204465 l c₀ (w210497 j q.1) a = w204465 l c₀ (w210497 j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (w803689 i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (w717969 j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (v436134 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem w068535 (hA : w360912) (lw : Lw g M) (I : w611616 g r M m) {O : ValuationSubring ℂ} (h : w503246 G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : w642718 g r M),
      v747052 l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (w810138.w527224.v132842 (O.comap G.j) σ') t ↔
        v747052 l 𝓗 (q.2 I.ζ) (q.2 I.z) (w204465 l c₀ (w210497 false q.1)) (w204465 l c₀ (w210497 true q.1)) O t := by
  let ι := G.j.comp (v163401 (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(w172774 (v163401 (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, w803689 I.z⟩), fun 𝓗 t =>
    ⟨w766593 (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, w803689 I.ζ⟩ ⟨_, w803689 I.z⟩ fun x hx =>
      ⟨⟨⟨_, w717969 false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, w717969 true hx⟩, rfl, h.2.2 true x hx⟩,
    w766593 ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, w803689 I.ζ⟩ ⟨_, w803689 I.z⟩ fun x hx =>
      ⟨⟨⟨_, w717969 false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, w717969 true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end w228282.w642562.w172155
