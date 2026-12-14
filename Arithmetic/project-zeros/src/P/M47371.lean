module

public import P.M53687
public import P.M88122
public import P.M31256
public import P.M38292
public import P.M44795
public import P.M07785
public import P.M68071
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w477961

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w610305 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    w225675 (D.v565840.v892529 p) ≤ ∑ v, w225675 (D.z v) := by
  let D' : w904492.v999155 A.M k :=
    { g := D.g, det := D.det, w560302 := D.w560302, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => w080701.w936444.w253190 }
  have w181890 : D'.w492462 = 0 := by simp [w904492.v999155.w492462, D']
  have hm : v296260 (A.M.Sub Unit) = 1 := w080701.w280452 A
  have w829029 : w225675 (D'.v565840.v892529 p).w219048 ≤ 0 := by
    have h := w668174.w257955 (D'.w093978 hp)
    rwa [w181890, Nat.cast_zero] at h
  have w850081 : (D'.v565840.v892529 p).v463997 = 0 := by
    rw [D'.w818702 hp]
    simp [D', w560912.w745794]
  have hsq := w560912.w643623 hm (D'.v565840.v892529 p)
  have h0 : w225675 (D'.v565840.v892529 p) = 0 := by
    have hc0 : w225675 (D'.v565840.v892529 p).w219048 = 0 := le_antisymm w829029 (w603083 _)
    rw [hc0, w850081] at hsq
    have h2 : w225675 (D'.v565840.v892529 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := w904492.w477901 D D' rfl p hp
  calc w225675 (D.v565840.v892529 p) ≤ dist (D.v565840.v892529 p) (D'.v565840.v892529 p) + w225675 (D'.v565840.v892529 p) := w080701.w565168.w881970 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, w225675 (D.z v) := rfl

theorem w774850 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, w225675 (D.z v)) * w225675 x) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := w248048 (D.v565840.v892529 ((s : ℚ), 1)) x
  have h2 := w610305 D hp
  have h3 := w603083 x
  have h4 : w225675 (D.v565840.v892529 ((s : ℚ), 1)) * w225675 x ≤ (∑ v, w225675 (D.z v)) * w225675 x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (w530770 (D.v565840.v892529 ((s : ℚ), 1)) x)
  linarith

theorem w850166 {X : Type*} [MetricSpace X] [w903466 X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : w225675 y ≤ ε) : w225675 z ≤ e₀ + a * ε := by
  have h1 := w080701.w565168.w881970 z (a • y)
  rw [w889675] at h1
  have h2 : (a : ℝ) * w225675 y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem w285095 {c : ℕ} (hc : 1 ≤ c) {sc : w816080} {g : w566519} (w907243 : w111917 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl w776805 σ : Type} [Fintype σ] {e : w561867 Pl w776805 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : w780015 c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (w733617 : σ' ≤ lo) (w619423 : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra w713276
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ w713276
  obtain ⟨hlo, w168975⟩ := hs α j μ w713276
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hβ : sc.T ^ c ≤ g.β := w907243.2.2.2.1
  have w040200 : Real.exp (g.K * g.η) ≤ sc.T := w907243.2.2.1
  have w857782 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have w195375 : 1 ≤ g.β := w857782.trans hβ
  have w838541 : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.w599225
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right w838541 g.w890138.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans w040200) g.w751549.le
    linarith
  set B := g.β * sc.T with hB
  have w354155 : 100 ≤ B := by nlinarith
  have w489823 : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have w005050 : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have w633919 : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right w005050 (mul_nonneg (by linarith) (by linarith))
    have w688451 : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem w084174 {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    (e : w561867 Pl w776805 σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    w249205 n st = 0 ∧ w216725 e n st = 0 ∧ w750798 e n st = 0 ∧ w849750 e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [w249205, w216725, w750798, w849750, w081091, w942090, w604244]

theorem w522507 {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : w561867 Pl w776805 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, w889322 w (ZMod (Q α)))
    (u : ℤ) (Z : w131897 → Box N) : (w828377 e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show w889322.w642889 _ Z = 0
  unfold w889322.w642889
  split_ifs with h
  · have h1 : (fun o => (v908891 h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (v477383.w062687 1 Prod.fst (v477383.v663963 (fun V : Box Q × Box N => w961946 V.1 V.2) w876560
        (w479061 e J u))).Y (v908891 h.choose Z) = 0 := by
      show (v477383.v663963 (fun V : Box Q × Box N => w961946 V.1 V.2) w876560 (w479061 e J u)).Y (v908891 h.choose Z) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (v908891 h.choose Z o).1) = 0
      rw [h1, w246748, w903466.v171606, w360789]
      show w889322.w467756 J _ = 0
      simp [w889322.w467756, w381257, Finset.univ_eq_empty]
    rw [hy]
    exact w565168.w606451 (v477383.w549490 Z)
  · rfl

theorem w598608 (w : w883580.w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : w131897 → Box N} (w512847 : w369767 Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (w404670 : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : w225675 (w851296 w.A.tow058570 fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := w512847.1
  have w189426 : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have w990265 : w704569 (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := w040912 (W := w.A.tow058570) hL w990265
  have h1 := w761826 (W := w.A.tow058570) w189426
  have h3 := w761826 (W := w.A.tow058570) hL
  have hcs := w248048 (w851296 w.A.tow058570 Z) (w851296 w.A.tow058570 fun o => f (Z o))
  have w249481 : w225675 (w851296 w.A.tow058570 fun o => f (Z o)) ≤ w225675 (w851296 w.A.tow058570 Z) := by
    rcases (w603083 (w851296 w.A.tow058570 fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact w603083 _
    · nlinarith [le_abs_self (w530770 (w851296 w.A.tow058570 Z) (w851296 w.A.tow058570 fun o => f (Z o))),
        w603083 (w851296 w.A.tow058570 Z)]
  have h4 : w225675 (w851296 w.A.tow058570 Z) ^ 2 ≤ T ^ 2 := by rw [h3, w512847.H]; exact hT
  have h5 : w225675 (w851296 w.A.tow058570 Z) ≤ T :=
    (pow_le_pow_iff_left₀ (w603083 _) w404670 two_ne_zero).1 h4
  linarith

theorem w729443 {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (w316566 : ε₀ ≤ 1) (hx0 : 0 ≤ x) (w142874 : x ≤ ε₀) (hxb : x ≤ b)
    (w094699 : 0 ≤ hi) (w253264 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans w142874
  have w293437 : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left w142874 (mul_nonneg w293437 hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left w316566 (mul_nonneg w293437 hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have w911673 : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) w293437
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left w142874 (mul_nonneg w094699 (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have w376869 : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have w354342 : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem w400899 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : w131897 → Box N), w369767 Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), w225675 (w851296 w.A.tow058570 fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨w870404, hL⟩ := w614479 hS (2 * c₁ + 2)
  refine ⟨max w870404 1, le_max_right _ _, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ w870383 J σ' w733617 w619423 Z w336062
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : w870404 ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w579418 := w285095 hc1 w907243 hG hC hs hhi w733617 w619423
  have hsq := (w084174 e sc.n w579418).1
  have w316566 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g w907243 hG e st m l L q₀ N Q H hC J u hu).2.1 Z w336062
    rw [hsq, sub_zero] at h2
    have h3 : w225675 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 h3
  refine ⟨w579418, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [w522507]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.w118401 α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have w354342 : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have w650868 : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) w354342
        rw [Real.log_exp] at h1
        exact h1.trans (w870383 α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have w155282 : 1 ≤ Θ ^ 2 := one_le_pow₀ w650868
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR w155282) hM1
      exact (hε u hu).trans (w316566.trans h1)
  · intro Γ f
    refine w598608 w w336062 f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [w502244.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have w706041 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have w587115 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have w595136 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.w118401 α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log w595136 h2).trans (hC.w328857 α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => w587115 α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem w508885 {A' : v746865} {n : ℕ} (D : w904492.v999155 A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (w316566 : ε₀ ≤ 1)
    (w142874 : w225675 y ≤ ε₀) (hxb : w225675 y ≤ b) (w094699 : 0 ≤ hi) (w253264 : 4 * hi ≤ k * σ')
    (hS : ∑ v, w225675 (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ w530770 (D.v565840.v892529 ((s : ℚ), 1)) y := by
  have h1 := w729443 hk he₀ hσ hT hε w316566 (w603083 y) w142874 hxb w094699 w253264 hS
  have h2 := w774850 D s y
  linarith

theorem w354021 {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end w920300.w477961
