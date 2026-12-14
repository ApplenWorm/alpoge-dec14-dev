module
public import P.M32276
public import P.M42752
public import P.M32419
public import P.M42796
public import P.M19620
public import P.M45505
public import P.M03106
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w148404
open w357961 w903466 w357961.w080701 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

theorem w156876 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem w566234 (w : w178017 L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  nlinarith


theorem w863706 (ST : w621322 w sc g w501155 S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w420040 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.w712866
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have w828013 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have w258905 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.w261954 α
    have w728137 : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem w403699 (ST : w621322 w sc g w501155 S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    w081091 ST.w454187.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.w454187.e * ST.w454187.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hspec := w389565 sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.w454187.n = sc.n := ST.w491744.2.1
  have hg : w081091 ST.w454187.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.w454187.n * (g.K * g.η) := w796912 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.w337124 α
  have he : 100 * ST.w454187.e * ST.w454187.T ≤ 1 := by
    rw [ST.e'', ST.w491744.2.2.2.2]
    have w828013 : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact w828013
  have := w863706 ST α
  linarith

theorem w491905 (w : w178017 L) {sc₁ : w816080} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (w031389 : ∀ α, w.w514595 sc₁ w501155 (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, w081091 sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, w131897 → w778835 w.D (qq α)) (hY : w369767 fun ω α => Y α ω) :
    w225675 (w.w664843 w031389 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := w178017.w456928 w w031389 hs hY
  have hsum : ∑ α, (w081091 sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (w081091 sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : w225675 (w.w664843 w031389 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc w225675 (w.w664843 w031389 s' Y) = √(w225675 (w.w664843 w031389 s' Y) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem w924398 (ST : w621322 w sc g w501155 S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : w131897 → ST.w673210} (hG : Loc G) :
    w225675 (w851296 w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hpos : ∀ α, (0 : ℝ) < (ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have w416294 : (0 : ℝ) < ST.w166199 α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w767044 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have w462345 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have w258905 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have w828013 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have w767044 : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have w416294 : (0 : ℝ) ≤ ST.w166199 α := Nat.cast_nonneg _
    have w908310 : (ST.w166199 α : ℝ) ≤ q α := by nlinarith [ST.w961481 α]
    have w361625 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.w261954 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.w673210 : ℝ) =
      ∏ α, ((ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [w621322.w673210, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.w673210) := w340130 hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : w225675 (w851296 w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [w761826 hG]; exact hH
  calc w225675 (w851296 w.W G) = √(w225675 (w851296 w.W G) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem w318486 (w : w178017 L) {z : ℝ} {w052507 : σ → Type} [∀ α, Fintype (w052507 α)]
    [∀ α, Nonempty (w052507 α)] [∀ α, DecidableEq (w052507 α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (w573381 : ∀ α, Real.log (Fintype.card (w052507 α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, w778835 w.D (q α) × w052507 α → Γ α) (X : w131897 → ∀ α, w778835 w.D (q α))
    (Rx : w131897 → ∀ α, w052507 α) (hU : w369767 (v908891 X Rx)) :
    w225675 (w381257 Finset.univ fun α => s' α • w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, w131897 → w778835 w.D (q α) × w052507 α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, w778835 w.D (q α)) × (∀ α, w052507 α)) ≃ (∀ α, w778835 w.D (q α) × w052507 α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have w336062 : w369767 fun ω α => Z α ω := w063112.w523873 hU e
  have hI : w380137 Z := (w834876.mp w336062).2
  have hL : ∀ α, Loc (Z α) := fun α => ((w834876.mp w336062).1 α).1
  have w990265 : ∀ α, w704569 (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have w908336 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.w966344 (hL α) (w990265 α)
  have hC := w.tov166225.toExt.w038301
  have hc : ∀ α, w521195 (s' α • w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      v050344 (Z α) (s' α • w851296 w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (w386961 (w908336 α)), (w140289 _).1.smul _ _ ((w866599 (w908336 α)).mono (w990265 α))⟩
  obtain ⟨-, hn, -⟩ := w154686 (h := w.tov166225) hI hc hc
  have hper : ∀ α, w225675 (s' α • w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have w119855 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := w899499 (hL α) (w990265 α)
    have w775326 : H (Z α) ≤ Real.log (Fintype.card (w778835 w.D (q α) × w052507 α)) := w340130 (hL α)
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have w961853 : (0 : ℝ) < Fintype.card (w052507 α) := by exact_mod_cast Fintype.card_pos
    have w009678 : Real.log (Fintype.card (w778835 w.D (q α) × w052507 α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (w052507 α)) := by
      rw [Fintype.card_prod, w.w024311, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos w190203 _).ne' w961853.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have w344415 : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have w387121 : w225675 (w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [w761826 (w908336 α)]; linarith [hq α, w573381 α]
    rw [w889675, mul_pow]
    have h0 : 0 ≤ w225675 (w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * w225675 (w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * w225675 (w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right w344415 h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left w387121 (sq_nonneg _)
  have h2 : w225675 (w381257 Finset.univ fun α => s' α • w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(w225675 (w381257 Finset.univ fun α => s' α • w851296 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (w603083 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end w883580.Field.v690086.w148404
