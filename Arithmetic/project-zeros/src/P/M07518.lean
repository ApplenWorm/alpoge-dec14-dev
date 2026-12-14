module

public import P.M22798
public import P.M97387
public import P.M42036
public import P.M73694
public import P.M53885
public import P.M14974
public import P.M50030

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w946890 (w : w883580.Field.v690086.w178017 L) : w962033 (0 : w.W.M.F) = 0 := by
  refine (w999140 (0 : w.W.M.F)).1 fun p _ => ?_
  simp [w530770, w225675, dist_comm]

theorem w458207 : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have w004267 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [w004267]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem w474368 (hc : 1 ≤ c) (w009678 : 2 ≤ c) {m q : ℕ} [NeZero q] {a : w354910 L} {X : w131897 → w778835 w.D q}
    (ta : w733139 w sc c B m a) (hq : w668408 w sc m q) (hX : w369767 X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.w293067 a q X) ≤ sc.e / sc.T ^ 2) :
    w225675 y ≤ sc.T / 2 ∧ w225675 (w962033 y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 := sc.w126749
  have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.w353427 hc w009678 ta hq hX
  have hxn : 0 ≤ w225675 (R.w293067 a q X) := dist_nonneg
  have hx : w225675 (R.w293067 a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have w631905 : w225675 y ≤ dist y (R.w293067 a q X) + w225675 (R.w293067 a q X) := dist_triangle _ _ _
  have hp0 : w962033 (R.w293067 a q X) = 0 := (w999140 _).1 (R.w252960 X ta hq hX)
  have hp := w849039.w188791 y (R.w293067 a q X)
  rw [hp0] at hp
  have hz : w225675 (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.w174030.trans (by rw [div_le_iff₀ w404670]; linarith)
  have w369559 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le w944431
  have w897052 : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le w944431
  constructor
  · linarith
  · linarith

theorem w826326 {m q : ℕ} [NeZero q] {b : w354910 L} {X : w131897 → w778835 w.D q} (tb : w733139 w sc c B m b)
    (hq : w668408 w sc m q) (hX : w369767 X) : (R.w293067 b q X).v463997 = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have ht := (R.w973593 m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [w352282.w191323 (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem w490446 (hc : 1 ≤ c) (w009678 : 2 ≤ c) {g : w566519} {m q : ℕ} [NeZero q] {b : w354910 L}
    {X : w131897 → w778835 w.D q} (hb : w354910.w662836 g m b) (tb : w733139 w sc c B m b)
    (w763032 : w733139 w sc c B m (w843326.w646621 ⟨sc.e, sc.w126749.le⟩ b)) (hq : w668408 w sc m q) (hX : w369767 X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.w293067 b q X) (R.w293067 (w843326.w646621 ⟨sc.e, sc.w126749.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.w795979 hc w009678 tb w763032 hq hX
  have h2 := w843326.w657366 hb (ε := ⟨sc.e, sc.w126749.le⟩) sc.w126749
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.w126749.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.w126749
  have h4 : √(w060503 m b (w843326.w646621 ⟨sc.e, sc.w126749.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(w060503 m b (w843326.w646621 ⟨sc.e, sc.w126749.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem w706396 (g : w566519) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.w451918 c sc g) {m₀ q₀ : ℕ}
    (hA₀ : w668408 w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, w491383, w874779, w691213, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right w874779 w404670.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have w206306 : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have w971163 : 0 < sc.lo := by linarith
  have w154330 : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [w458207]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have w623814 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have w565757 : 0 ≤ Real.log sc.T := by linarith
  have w320922 : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have w146394 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := w623814.trans (Real.log_le_log w971163 hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left w146394 (Nat.cast_nonneg _)).trans sc.w746105
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w517172 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have w365256 : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) w491383
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos w404670]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨w094685, w423175⟩ := hA₀
    have w722820 : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log w971163 hq
      linarith
    have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, w365256, hn, w517172, hd⟩

theorem w970688 (g : w566519) (hc : 1 ≤ c) (w009678 : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.w451918 c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ w225675 (ℓ i).1 ≤ sc.T / 2 ∧ w225675 (ℓ i).2 ≤ sc.T / 2 ∧
        w225675 (w962033 (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ w225675 (w962033 (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : w354910 L) (X : w131897 → w778835 w.D q), 1 ≤ m → m ≤ sc.n → w354910.w662836 g m a →
        w354910.w662836 g m a' → w668408 w sc m q → w369767 X →
        (R.w293067 a q X, R.w293067 a' q X) ∈ w038703 w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ w668408 w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, w365256, hn, w517172, hd⟩ := w706396 g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 := sc.w126749
  have w779677 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.v072991 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.w126749.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with w902749
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ w225675 p.1 ≤ sc.T / 2 ∧ w225675 p.2 ≤ sc.T / 2 ∧
      w225675 (w962033 p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ w225675 (w962033 p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : w354910 L) (X : w131897 → w778835 w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ w354910.w662836 g m a ∧
        w354910.w662836 g m a' ∧ w668408 w sc m ((i.2.2 : ℕ) + 1) ∧ w369767 X ∧ w843326.v775217 g sc.n N ε a = i.1 ∧
        w843326.v775217 g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.w293067 (w843326.w646621 ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.w293067 (w843326.w646621 ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have w740289 : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le w944431).trans (le_mul_of_one_le_right he0.le w944431)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact w973854.v728609 hT hc hK (by rw [w779677]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, w911673, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, w911673⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : w225675 (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.v665726 (h := w.toExt)).mono (by linarith [sc.w935568]) (by linarith [sc.w935568])
      rw [h0]
      simp only [w946890 w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← w779677]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : w733139 w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have w204830 : w733139 w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : w733139 w sc c B m (w843326.w646621 ε a) := ⟨hm, hmn, g, hg, hB, w843326.w786112 ε ha⟩
    have w579078 : w733139 w sc c B m (w843326.w646621 ε a') := ⟨hm, hmn, g, hg, hB, w843326.w786112 ε ha'⟩
    let i : C × C × Fin (Q + 1) := (w843326.v775217 g sc.n N ε a, w843326.v775217 g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, w590547⟩ := R.approx X t0 hq hX
      obtain ⟨y', w198820, w730102⟩ := R.approx X w579078 hq hX
      obtain ⟨n1, p1⟩ := R.w474368 hc w009678 t0 hq hX hd y w590547
      obtain ⟨w570428, p2⟩ := R.w474368 hc w009678 w579078 hq hX hd y' w730102
      exact ⟨(y, y'), hyr, w198820, n1, w570428, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, w590547, w730102⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, w070077, -, hX₁, hc₁, w431313, hd₁, w089973⟩ := hℓ i hi
    have he₁ : w843326.w646621 ε a₁ = w843326.w646621 ε a := w843326.w672277 le_rfl ha₁ ha hm₁ hmn hc₁
    have w681563 : w843326.w646621 ε a₁' = w843326.w646621 ε a' :=
      w843326.w672277 le_rfl w070077 ha' hm₁ hmn w431313
    rw [he₁] at hd₁
    rw [w681563] at w089973
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have w495259 : γ • R.w293067 (w843326.w646621 ε a) (k + 1) X₁ = R.w293067 (w843326.w646621 ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have w525732 : γ • R.w293067 (w843326.w646621 ε a') (k + 1) X₁ = R.w293067 (w843326.w646621 ε a') (k + 1) X := by
      rw [R.eqv w579078 hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have w804651 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.w890138.le
      have w459353 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) w517172
      have w958299 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [w779677]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul w958299 w459353 (Nat.cast_nonneg _) w404670.le) w365256 w804651 (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.w826326 ta hq hX, R.w826326 w204830 hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.w293067 a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.w293067 a (k + 1) X) (R.w293067 (w843326.w646621 ε a) (k + 1) X) +
              dist (R.w293067 (w843326.w646621 ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.w490446 hc w009678 ha ta t0 hq hX hA
          · rw [← w495259, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.w293067 a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.w293067 a' (k + 1) X) (R.w293067 (w843326.w646621 ε a') (k + 1) X) +
              dist (R.w293067 (w843326.w646621 ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.w490446 hc w009678 ha' w204830 w579078 hq hX hA
          · rw [← w525732, _root_.dist_smul, dist_comm]
            exact w089973
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end w920300.v476373
