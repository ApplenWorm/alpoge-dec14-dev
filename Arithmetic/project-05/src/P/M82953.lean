module
public import P.M49635
public import P.M25474
public import P.M08688
public import P.M00253

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField Height Module MvPolynomial w351061 w439130.V w439130.V.w618655

open Classical in
theorem w205434 {G : ℕ → ℕ} (hL : v074912.v602443 G) (hG : w767388 G) (S : w192698) (g : ℕ) (θ : S.k)
    (hS : S.w534570 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (w605702 : ∀ i, w536890 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t)
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i))
    (w107538 : Basis (Fin T₀.card) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (w637352 : w798481.w360299 (w258928 (v220501 θ lam y) w107538) (w037091 T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (v220501 θ lam y))) (𝒢 : Finset (gen (v220501 θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, w913216 2 (w258928 (v220501 θ lam y) w107538).x (β i)) ∧
        (w258928 (v220501 θ lam y) w107538).w965591 β ≠ 0) ∧
      Field.w133511 (G^[20] m) ((w258928 (v220501 θ lam y) w107538).x ∘ w037091 T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : v294081 (gen (v220501 θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (w258928 (v220501 θ lam y) w107538).x b ∈ z.A) →
        (∃ s, z.val (v015178 S θ lam y hθ n o j₀ w107538 (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, w142145 S.ω.Λ v fun l => z.val (v779970 S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (v015178 S θ lam y hθ n o j₀ w107538 (J s))) ≤
            w449595 (fun β : B => z.val ((w258928 (v220501 θ lam y) w107538).w965591 (β : Fin T₀.card → gen (v220501 θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (v220501 θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have w695476 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨w314780, w407423, w614938⟩ := w775173 hL hG S g θ hS hθ C N p n o y lam w605702
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind w240261 w107538 w637352
  refine ⟨frames S θ lam y w107538, v157218 S θ lam y hθ n w107538, w314780,
    fun β hβ => ⟨w407423 β hβ, (Finset.mem_filter.1 hβ).2⟩, w614938, ?_⟩
  intro F _ _ z w338755 hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have w211035 : v961706 S θ lam y hθ ∈ z.A := w338755 _ (by simp [v157218])
  have w884877 : z.val (v779970 S θ lam y j₀ (o j₀)) = 1 := by
    rw [show v779970 S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, v511997]
  set w600593 : Fin e → F := fun s => z.val (v015178 S θ lam y hθ n o j₀ w107538 (J s))
  set PB : (F → ℝ) → ℝ := fun f => w467246 f g (w903084 S θ lam y hθ z)
  have w982678 : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have w984976 : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      w185648 S θ lam y j b (τ i) (ε (τ i)) ∈ w223371 S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y w107538 := fun j b τ ε h =>
    (w300680 S θ lam y hθ n w107538 _ (w984976 j b τ ε)
      fun h0 => h (by rw [h0, v767216])).1
  have w720892 : ∀ (f : F → ℝ) (K L : ℝ), f (w600593 s₀) ≤ K * L → 0 < f (w600593 s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set w097148 : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (v779970 S θ lam y j₀ l) = 0 then 1 else 0 with w582384
  have w748424 : ∀ b, ∀ l ∈ S.ω.Λ b, w097148 b l = 0 := fun b l hl => by simp [w582384, hl]
  have w604402 : ∀ b, z.val (v779970 S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (w185648 S θ lam y j₀ b l (w097148 b l)) ≠ 0 := by
    intro b hb l
    rw [w668384 S θ lam y hθ n w107538 z w338755 hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [w748424 b l hl]
      simpa using div_ne_zero (w106572 S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z w211035
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (v779970 S θ lam y j₀ l) = 0
      · simp [w582384, hl, h0]
      · simpa [w582384, hl, h0] using div_ne_zero h0 hb
  have w341373 : ∀ b, z.val (v779970 S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (w185648 S θ lam y j₀ b l (w097148 b l)) ≠ 0 := fun b hb l _ => w604402 b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (v779970 S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (v779970 S θ lam y j₀ l)) ≤ f (z.val (v779970 S θ lam y j₀ b)) := by
    intro f h1 w783849
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (v779970 S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [w884877, h1, h0, w783849] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with w948971
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y w107538, ∀ s,
      v (w600593 s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (w593078 S θ lam y w107538 β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (v779970 S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have w775088 : ∀ l, v (z.val (v779970 S θ lam y j₀ l) / z.val (v779970 S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => w333792 S θ lam y g hS hθ n w107538 z w338755 hx j₀ b hb v w775088 i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j₀ b l (w097148 b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [w668384 S θ lam y hθ n w107538 z w338755 hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((w097148 b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (w097148 b l).isLt
        linarith [w775088 l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := w982678 (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (w537644 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j₀ b (τ i) (w097148 b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have w728137 : ∏ i, v (z.val (w537644 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j₀ b (τ i) (w097148 b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := w982678 (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 w728137 (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, w600593 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (w537644 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j₀ b (τ i) (w097148 b (τ i))))) *
        z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j₀ b (τ i) (w097148 b (τ i))) := fun s => by
      have h0 := w095826 S θ lam y hθ n o w hy' j₀ w107538 (J s) z
      have h1 := h0 w338755 j₀ b hb
      have h2 := h1 (w097148 b) (w748424 b)
      have h := h2 (w341373 b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := w306279.w710551 (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v w600593
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (w537644 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j₀ b (τ i) (w097148 b (τ i)))))
      (fun τ => z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j₀ b (τ i) (w097148 b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := w982678 (fun x => v x)
      simp only [w948971, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (w097148 b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have w083233 : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    w306279.w439816 ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set w702044 : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have w893269 : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (w083233 ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact w893269 ν j'
  have w661133 : ∀ ν, 0 ≤ w702044 ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (w982678 _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (v779970 S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (w185648 S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y w107538 ∧
        ∀ s, ν (w600593 s) ≤ w702044 ν *
          ν (z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb w775088 ε hε0 w379503
    have hloc : ∀ s, w600593 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (w537644 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := w095826 S θ lam y hθ n o w hy' j₀ w107538 (J s) z
      have h := h0 w338755 j b hb ε hε0 (fun l _ => w379503 l)
      convert h using 4
    have w239942 : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [w668384 S θ lam y hθ n w107538 z w338755 hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (w775088 l) (w083233 ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (w537644 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j b (τ i) (ε (τ i))))) ≤ w702044 ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (w048365 S θ lam y g hS hθ n w107538 z w338755 hx j b hb ν w775088 _ _) (w239942 _)
              (apply_nonneg _ _) (w982678 _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := w253963 (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν w600593
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (w537644 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j b (τ i) (ε (τ i))))
      (w702044 ν) (w661133 ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y w107538,
      (∀ s, ν (w600593 s) ≤ w702044 ν * ν (z.val (w593078 S θ lam y w107538 β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases w250827 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have w671714 : 0 < ν (z.val (v779970 S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have w775088 : ∀ l, ν (z.val (v779970 S θ lam y j₀ l) / z.val (v779970 S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one w671714]; exact hbmax l
      obtain ⟨τ, w770460, hτ⟩ := hgen ν j₀ b hb w775088 (w097148 b) (w748424 b) (w604402 b hb)
      exact ⟨_, w770460, hτ, fun i => w604402 b hb _, fun h => absurd w250827 h⟩
    · obtain ⟨j, b, hΛ, hb, w848892⟩ := hT ν w250827
      have w671714 : 0 < ν (z.val (v779970 S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have w775088 : ∀ l, ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one w671714]; exact w848892 l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (w775088 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b) + 1)
            (-(z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b) + 1 +
            -(z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have w379503 : ∀ l, z.val (w185648 S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← w668384 S θ lam y hθ n w107538 z w338755 hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, w770460, hτ⟩ := hgen ν j b hb w775088 ε (fun l hl => by rw [hΛ] at hl; simp at hl) w379503
      refine ⟨_, w770460, hτ, fun i => w379503 _, fun _ i => ?_⟩
      show ν (z.val (w185648 S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [w668384 S θ lam y hθ n w107538 z w338755 hx j b _ _ hb]
      exact hunit _
  choose w132389 w524668 w930635 using hinf
  choose w115793 w480332 w594884 w713276 hunit using hfin
  refine ⟨fun v => ⟨w132389 v, w524668 v⟩, fun ν => ⟨w115793 ν, w480332 ν⟩, ?_⟩
  have w439582 := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at w439582
  have w304552 : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have w128505 : ∀ ia, w114677 S θ lam y ia ∈ z.A := fun ia => w338755 _ (by simp [v157218])
  obtain ⟨w378146, w899684, w452133, hbound⟩ := w959417 hL hG (w903084 S θ lam y hθ z) g m T₀.card N A n
    (w455179 S θ lam y g hS hθ w605702 z w211035 w128505) w304552 hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have w572634 := w782690.w714941 w600593 s₀ hs₀
    (fun β : frames S θ lam y w107538 =>
      z.val ((w258928 (v220501 θ lam y) w107538).w965591 (β : Fin T₀.card → gen (v220501 θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (v220501 θ lam y)) i))
    (fun v => ⟨w132389 v, w524668 v⟩) (fun ν => ⟨w115793 ν, w480332 ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := w930635 v s₀; rw [show z.val (w593078 S θ lam y w107538 (w132389 v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := w594884 ν s₀; rw [show z.val (w593078 S θ lam y w107538 (w115793 ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => w713276 ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) w378146 w930635 w702044 w899684 w452133 w594884
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (w702044 ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans w572634 (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra w250827
    exact hν (if_neg (by push_neg; exact hunit ν w250827))

end w387988.w430892.w870462
