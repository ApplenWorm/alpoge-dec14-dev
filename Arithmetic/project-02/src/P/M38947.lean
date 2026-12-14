module
public import P.M11172
public import P.M68711
public import P.M15138
public import P.M13364
public import P.M97310
public import P.M56592
public import P.M26918
public import P.M72177

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w200707
open NumberField Height Module MvPolynomial w439130.V w439130.V.w618655

variable {G : ℕ → ℕ}

theorem w833966 (hG : w767388 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem w016201 (hG : w767388 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (w833966 hG _).le

theorem w877084 (hG : w767388 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := w833966 hG (G^[i] b); omega

theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (w016201 hG t _)

theorem w522362 (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem w967015 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := w513829.2 b
  simp only [Function.iterate_one, w126701] at h
  refine le_trans (w496146 w513829.1 ?_ le_rfl) h
  have := w877084 w513829.1 99 b
  omega

theorem w568469 {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : w854558 m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem w002415 {σ : Type} (m : ℕ) : v992012 m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem w586498 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem w730385 {Φ : ω.w126505 o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.w534570 g c U T) : Φ.w534570 g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, w586498 h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => w615998.w968506 h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨w615998.w968506 h (hΦ.2.2.2.2.2.2 l).1, fun i => w615998.w968506 h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem w968304 {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : v992012 m p) : w913216 m w (aeval w p) :=
  ⟨p, 1, hp, w002415 _, by simp, by simp⟩

end w200707

open NumberField Height Module MvPolynomial w439130.V w439130.V.w618655 w200707

theorem w161442 : w200707 := by
  intro G G' w513829 hT w982678 w114902 hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ w214820 ι' _ σ e w789497 hcard w619246 hNO F _ _ z
    hz V
  classical
  have hG : w767388 G := w513829.1
  set y := w970900 c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have w346044 : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have w858070 : r + 1 ≤ g := by omega
  have w148649 : Fintype.card γ ≤ g := by omega
  have w619423 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => w967015 w513829 hi g
  have w571671 : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have w799057 : ∀ m a, m ≤ G' g → w854558 m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (w615998.w968506 hm ha)
  obtain ⟨S₀, w128228, w209012⟩ := w067768.w744959 hG y hind (G g)
    (w346044.trans (by simpa using w016201 hG 1 g))
  let S : Finset K := S₀.filter fun u => w854558 (G g) y u
  have w609939 : ∀ u, w854558 (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨w209012 u hu, hu⟩
  have w279961 : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (w128228.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : w198150 := w615998.w228390 hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let w248374 : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have w981180 : ∀ l, w854558 g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have w003287 : ∀ b, ξ b ≠ 0 → ∀ l, w854558 (G g) y (ξ l / ξ b) := fun b hb l =>
    w615998.w064642 hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, w854558 (G^[2] g) y (s b i) := fun b hb i => by
    simpa using w615998.w722959 hT hG hΦ hb (w619246 i)
  have w571516 : v074912.w353828 G := hT.1.1
  have w585401 : ∀ b, ξ b ≠ 0 → ∀ i, w854558 (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (w571516 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [w571671] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, w854558 (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (w571516 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (w615998.w968506 (w496146 hG (by norm_num) le_rfl) (hss b hb i)) (w585401 b hb i₀)).2.1
    rw [w571671] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, w854558 g y (c' j) := fun j => w615998.w319448 hΦ j
  have w188932 : v074912.v687292 G := hT.1.2.2.2.2.2.2.2.1
  have w839725 : g ≤ G g := (w833966 hG g).le
  have w575570 : ∀ u ∈ S, ∀ i, w854558 (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have w625383 : w854558 (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have w977455 : E.w889322 (G g) fun j => D (E.y j) := by
      refine ⟨w346044.trans w839725, w346044.trans w839725, ?_⟩
      rintro (j | t)
      · show w854558 (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact w568469 y ((Nat.zero_le g).trans_lt (w833966 hG g))
      · exact w615998.w968506 w839725 ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : w854558 (G (G g)) y (Φ.D i u) := w188932 E (G g) D u w977455 w625383
    have hinv : w854558 (G (G g)) y u⁻¹ := (w571516 E (G g) u u w625383 w625383).2.2.2.1
    have h := (w571516 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => w496146 hG hi le_rfl
  have w010605 : E.w889322 m₂ c' :=
    ⟨w346044.trans (hm₂ 0 (by norm_num)), w148649.trans (hm₂ 0 (by norm_num)),
      fun j => w615998.w968506 (hm₂ 0 (by norm_num)) (hc' j)⟩
  have w787158 : ∀ b, ξ b ≠ 0 → ∀ i₀, E.w889322 m₂ (w248374 b i₀) := by
    intro b hb i₀
    refine ⟨w346044.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (w496146 hG (by norm_num) le_rfl)
      have w504046 : g ≤ G^[4] g := w016201 hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (w522362 hG w279961 (hnle.trans w504046)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (w522362 hG (w858070.trans w504046) (hcard.trans w504046)).1
      have w911673 : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (w522362 hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact w615998.w968506 (hm₂ 1 (by norm_num)) (w003287 b hb l)
      · exact w615998.w968506 (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact w615998.w968506 (hm₂ 3 (by norm_num)) (w575570 p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, w248374 b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O w515693 w598112
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => w515693 _ (hgen a)
    have w290170 : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 w290170).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have w846537 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (w598112 (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ w214820 ι' σ w619246 hNO O b hk hb
      (fun l => w598112 (Sum.inl l)) w846537
    exact hnot (w598112 (Sum.inr (Sum.inr (⟨u, w609939 u hu⟩, i))))
  have w465117 : w332159 G := hT.2.2.2.2.2.1
  obtain ⟨ν, w563615, hν, w623494⟩ := w097869.w337729 hG w465117 (G m₂) c' z
    (fun j => (w799057 g _ (by simpa using w619423 0 (by norm_num)) (hc' j)).1)
    (fun bp w539633 w713276 => (w799057 _ _ (show G (G (G^[6] g)) ≤ G' g by rw [w571671, w571671]; exact w619423 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => w615998.w968506
        ((hm₂ 0 (by norm_num)).trans (w833966 hG _).le) (hc' l))
        (w968304 c' w539633))).2 w713276)
  let B : Type := Option {β : K × Fin Φ.n // w854558 g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let w481528 : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have w816570 : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (w481528 β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (w481528 β) := by
    intro v
    let w727035 : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have w141082 : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ w727035 := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have w579418 : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, w874488.v798222.v767216, map_zero]
    by_cases hP : ∃ p ∈ w727035, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, w765190⟩ := Finset.exists_max_image w727035 (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have w569101 := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, w615998.w968506 (w016201 hG 7 (G g)) (Finset.mem_filter.1 w569101).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (w765190 p hp)), fun u hu i => ?_⟩
      by_cases w793388 : Φ.D i u = 0
      · rw [w579418 u i w793388]; exact (zero_le_one.trans hp1).trans (w765190 p hp)
      · exact w765190 (u, i) (w141082 u hu i w793388)
    · push_neg at hP
      refine ⟨none, by simp [w481528], fun u hu i => ?_⟩
      have h1 : v (w481528 none) = 1 := by simp [w481528]
      rw [h1]
      by_cases w793388 : Φ.D i u = 0
      · rw [w579418 u i w793388]; exact zero_le_one
      · exact (hP (u, i) (w141082 u hu i w793388)).le
  choose pick w042121 w936962 using w816570
  have w036682 : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (w481528 (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (w481528 (pick v)))) := by
    intro v
    set μ := v (w481528 (pick v)) with w348278
    have hμ1 : 1 ≤ μ := w042121 v
    have w049154 : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (w833966 hG m₂)
    have w196687 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have w772847 : 0 ≤ Real.log (ν v) := Real.log_nonneg (w563615 v)
    have w817782 : 0 ≤ Real.log (G m₂) := Real.log_nonneg w049154
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have w313712 : z.val (ξ o) = 1 := by rw [Φ.w821796.2.1]; exact w874488.v798222.v511997 z
    have w055743 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [w313712, h, map_zero, map_one] at this
      linarith
    have w529691 : ξ b ≠ 0 := fun h => w055743 (by rw [h]; exact w874488.v798222.v767216 z)
    have hg' : g ≤ G' g := by simpa using w619423 0 (by norm_num)
    have w956059 : ξ b ∈ z.A := (w799057 g _ hg' (w981180 b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (w799057 _ _ (w619423 2 (by norm_num)) (hss b w529691 i)).1
    have w775561 : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have w107972 : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [w867066.w805221 σ (w789497 i) w529691]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [w874488.v798222.v939105 z (hsA i) (pow_mem w956059 e), w874488.v798222.v855644 z w956059, map_mul, map_pow]
    have w931902 : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos w055743) e
    have w220495 : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [w775561, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg w931902.le]; exact iSup_congr w107972]
      rw [div_mul_cancel_right₀ w931902.ne']
    rw [w220495]
    by_cases w713276 : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at w713276
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [w713276, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := w713276
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, w710482⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := w710482 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact w874488.v798222.v767216 z)
    have w478351 : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => w710482 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (w799057 _ _ (w619423 3 (by norm_num)) (w585401 b w529691 i₀)).1
    have w100693 : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (w874488.v798222.v122144 z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (w248374 b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have w403622 : ξ l / ξ b ∈ z.A := (w799057 _ _ (w619423 1 (by norm_num)) (by simpa using w003287 b w529691 l)).1
        have h := w874488.v798222.v939105 z w403622 w956059
        rw [div_mul_cancel₀ _ w529691] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos w055743, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, w874488.v798222.v939105 z (hsA i) hfA, w100693, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact w710482 i (Finset.mem_univ _)
      · exact w936962 v p.1.1 p.1.2 p.2
    have w866059 : w451606 (G m₂) E.y z := fun a ha => hz a (w615998.w968506 (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact w619423 7 (by norm_num)) ha)
    have w268360 := w982678 E m₂ γ _ c' (w248374 b i₀) (s b i₀)⁻¹ w010605 (w787158 b w529691 i₀)
      (w615998.w968506 (w496146 hG (by norm_num) le_rfl) (w585401 b w529691 i₀))
      (hint b w529691 i₀ hsK) F z w866059 v μ (ν v) hμ1 (w563615 v) hylt (fun a ha w772803 => hν v a ha w772803)
    have w617967 : 0 < v (z.val (s b i₀)⁻¹) := by rw [w100693]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [w478351, w100693, map_inv₀]
    rw [hinv]
    have w714569 : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log w617967 w268360.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [w563615 v]))) w714569.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [w563615 v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log w617967 (w268360.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [w563615 v])) w714569.ne', Real.log_pow]
  have hΦ₁ : Φ.w534570 g₁ c U T := w730385 (w016201 hG 8 g) hΦ
  have w609823 : w451606 (G g₁) y z := fun a ha => hz a (w615998.w968506 (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact w619423 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := w114902 g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z w609823 a b'
  have w602399 : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (w481528 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (w481528 (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      w449595 (B := B) w481528 (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold w449595
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', w481528, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have w399057 : Real.log (w.1 (w481528 (pick w.1))) = Real.log (w (w481528 (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have w518826 : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have w703883 : v231767 e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (w481528 (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (w481528 (pick w.1)))) := by
    unfold v231767
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w036682 v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (w036682 w.1).2 (w518826 w))
  have w098827 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (w481528 (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (w481528 (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (w481528 (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (w481528 (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := w623494 V
  have w069535 : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [w571671]; exact w619423 7 (by norm_num)
  have w281137 : G m₂ = G^[7] g := w571671 6
  have w801821 : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have w376869 : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (w522362 hG w281137.le (w148649.trans (w016201 hG 7 g))).1
    have := Monotone.iterate hG.1 3 w376869
    rwa [← Function.iterate_add_apply] at this
  have w570428 : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (w522362 hG w281137.le ((w833966 hG g).trans_le (w496146 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have w074350 : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have w650350 : G g₁ = G^[9] g := w571671 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (w522362 hG (w281137.le.trans (w496146 hG (by norm_num) le_rfl)) w650350.le).2
    have := (w522362 hG (hp.trans (w496146 hG (by norm_num) le_rfl)) w801821).1
    exact this.trans (w619423 12 (by norm_num))
  have w809400 : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (w496146 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => w496146 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (w016201 hG i b)
    have w723505 : G m₂ ≤ G^[7] b := w281137.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (w522362 hG (hdb 7) w723505).2
    have w838305 : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (w522362 hG (w801821.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (w522362 hG (gb 8) (hdb 8)).1
    have w833019 : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have w862646 : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (w522362 hG (up w723505 (by norm_num)) w833019).2
    have w391383 := (w522362 hG (up x1 (by norm_num)) w838305).1
    have w804893 := (w522362 hG w391383 (up w862646 (by norm_num))).1
    exact w804893.trans (w967015 w513829 (by norm_num) b)
  unfold w473788.w496685 at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := w473788.w466381 F
  have w606593 : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have w439579 : 0 ≤ ω.w166049 fun l => z.val (ξ l) := w473788.w522358 ω _
  have w534096 : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have w788802 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have w325300 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have w353187 : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (w833966 hG m₂))).trans (by linarith)
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w819175 : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have w045458 := w602399.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left w353187 w579870).trans (le_mul_of_one_le_right (mul_nonneg w579870 w325300) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (w481528 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (w481528 (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.w166049 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) w325300
  have w080042 : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast w809400) (by linarith)
  have w773159 : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ w606593
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast w570428
  have w126696 : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.w166049 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.w166049 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w074350) (by linarith)
  have w884570 : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) w788802
  have w597132 : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg w819175 w579870) hL
  have w969214 : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.w166049 fun l => z.val (ξ l)) := mul_nonneg w819175 w439579
  push_cast at w080042 w126696
  rw [w069535] at hν'
  rw [hA, hB, w098827] at w703883
  linarith [w703883, hν', r1, r2, w080042, w773159, w126696, w884570, w597132, w969214]

end w387988.w430892
