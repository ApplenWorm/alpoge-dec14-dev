module

public import P.M41934
public import P.M87031
public import P.M48861
public import P.M45505
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701 w731463

variable {w : w178017} {sc : w816080} {g : w566519} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → v088177 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc (q α) (S α).w321324} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def w029214 (ST : w621322 w sc g S hi q J P s cS) (V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : w131897 → ∀ _ : σ, ZMod ST.h) (L : w131897 → ∀ α, ZMod (ST.D α)) : w131897 → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def w733106 (ST : w621322 w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : w131897 → ST.w673210) : w.A.M.F :=
  (w.w664843 ST.w173335 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.w664843 ST.w121925 (fun α => (s α).toNNReal)
        (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • w851296 w.A.tow058570 G

def w067262 (ST : w621322 w sc g S hi q J P s cS) : ℝ :=
  w176568 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.w454187.τ) ST.w454187.T

private theorem w156876 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem w733925 (ST : w621322 w sc g S hi q J P s cS) {G : w131897 → ST.w673210} (hG : w369767 G) :
    (w369767 fun ω α => (G ω).1 α) ∧
      w369767 fun ω α => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.w673210 → (∀ α, ZMod (ST.w166199 α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, w502788⟩ := he
      subst hu w502788
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have w157548 := congrArg (· / ST.D α) e1
        have w245098 := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at w157548
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at w245098
        have w573381 := ZMod.val_injective _ w157548
        exact ⟨add_right_cancel w573381, ZMod.val_injective _ w245098⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [w621322.w673210, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := w063112.w523873 hG (Equiv.ofBijective f hfb)
  exact ⟨w063112.w812984 hf, w063112.w812984 (w063112.w949131 hf)⟩

private theorem w491905 {sc₁ : w816080} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (w031389 : ∀ α, w.w514595 sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, w081091 sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, w131897 → ZMod (qq α))
    (hY : w369767 fun ω α => Y α ω) : w225675 (w.w664843 w031389 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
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

private theorem w863706 (ST : w621322 w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have w420040 : (1 : ℝ) ≤ ST.h := by
    have w560937 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact w560937.trans ST.w712866
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have w258905 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.w261954 α
    have w728137 : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem w403699 (ST : w621322 w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    w081091 ST.w454187.n (w775606 g (S α) (hi α) (s α) P (s α) k)
        (w775606 g (S α) (hi α) (s α) P (s α) k) + 100 * ST.w454187.e * ST.w454187.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hspec := w389565 sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.w454187.n = sc.n := ST.w491744.2.1
  have hg : w081091 ST.w454187.n (w775606 g (S α) (hi α) (s α) P (s α) k)
      (w775606 g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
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

private theorem w924398 (ST : w621322 w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : w131897 → ST.w673210} (hG : Loc G) :
    w225675 (w851296 w.A.tow058570 G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hcard : (Fintype.card ST.w673210 : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [w621322.w673210, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have w462345 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have w258905 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have w767044 : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have w416294 : (0 : ℝ) ≤ ST.w166199 α := Nat.cast_nonneg _
    have w908310 : (ST.w166199 α : ℝ) ≤ q α := by nlinarith [ST.w961481 α]
    have w361625 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.w261954 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.w166199 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have w190203 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.w673210) := w340130 hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (w190203 α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : w225675 (w851296 w.A.tow058570 G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [w761826 hG]; exact hH
  calc w225675 (w851296 w.A.tow058570 G) = √(w225675 (w851296 w.A.tow058570 G) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem w318486 {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (w573381 : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : v746865)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : w131897 → ∀ α, ZMod (q α))
    (Rx : w131897 → ∀ α, Fin (v α)) (hU : w369767 (v908891 X Rx)) :
    w225675 (w381257 Finset.univ fun α => s' α • w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, w131897 → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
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
  have hc : ∀ α, (s' α • w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))).v463997 = 0 ∧
      v050344 (Z α) (s' α • w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))).v463997 = 0 :=
      (A.tow058570.w292090 (w437213 (w908336 α))).1
    exact ⟨by rw [w560912.w064075, hm, mul_zero], (w140289 _).1.smul _ _ ((w866599 (w908336 α)).mono (w990265 α))⟩
  obtain ⟨-, hn, -⟩ := w154686 hI hc hc
  have hper : ∀ α, w225675 (s' α • w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have w119855 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := w899499 (hL α) (w990265 α)
    have w775326 : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := w340130 (hL α)
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have w961853 : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have w009678 : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul w190203.ne' w961853.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have w344415 : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have w387121 : w225675 (w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [w761826 (w908336 α)]; linarith [hq α, w573381 α]
    rw [w889675, mul_pow]
    have h0 : 0 ≤ w225675 (w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * w225675 (w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * w225675 (w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right w344415 h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left w387121 (sq_nonneg _)
  have h2 : w225675 (w381257 Finset.univ fun α => s' α • w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(w225675 (w381257 Finset.univ fun α => s' α • w851296 A.tow058570 (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (w603083 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem w424864 (ST : w621322 w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (w733106 ST s₀) ∧ ∀ G : w131897 → ST.w673210, w369767 G → (w733106 ST s₀ G).v463997 = 0 ∧ v050344 G (w733106 ST s₀ G) := by
  refine ⟨fun w779923 G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := w733925 ST hG
    have e1 := w178017.w280064 w ST.w173335 (fun α => (s α).toNNReal) w779923 (fun ω α => (G ω).1 α) hu
    have e2 := w178017.w280064 w ST.w121925 (fun α => (s α).toNNReal) w779923
      (fun ω α => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold w733106
    rw [w497732, w497732, smul_comm w779923 s₀, w700113 w779923 hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := w733925 ST hG
    refine ⟨?_, ?_⟩
    · unfold w733106
      have hm : (w851296 w.A.tow058570 G).v463997 = 0 := (w.A.tow058570.w292090 (w437213 hG.1)).1
      rw [w560912.w115079, w560912.w115079, w560912.w064075, w178017.w924028 w _ _ hu, w178017.w924028 w _ _ hy, hm]
      simp
    · unfold w733106
      have h1 : v050344 G (w.w664843 ST.w173335 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (w178017.w571911 w ST.w173335 _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : v050344 G (w.w664843 ST.w121925 (fun α => (s α).toNNReal) fun α ω =>
          w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (w178017.w571911 w ST.w121925 _ hy).mono fun ω ω' h => by simp only [w029214, h]
      have h3 : v050344 G (s₀ • w851296 w.A.tow058570 G) := (w140289 G).1.smul _ _ (w866599 hG.1)
      exact (w140289 G).1.box _ ((w140289 G).1.box _ h1 _ h2) _ h3

theorem w162635 (ST : w621322 w sc g S hi q J P s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, w131897 → ZMod (q α)) (hX : w369767 fun ω α => X α ω) :
    w225675 (w.v377735 J X) ≤ 3 * sc.T := by
  have hI : w380137 X := (w834876.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).v463997 = 0 ∧ v050344 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((w834876.mp hX).1 α), (J α).fix (X α) ((w834876.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := w154686 hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hsq : w225675 (w.v377735 J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold w178017.v377735
    rw [hn]
    calc ∑ α, w225675 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := w178017.w514595.w847700 w (J α) ((w834876.mp hX).1 α)
          have h0 := w603083 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := w603083 (w.v377735 J X)
  nlinarith

theorem w848227 (ST : w621322 w sc g S hi q J P s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, w131897 → ZMod (ST.w166199 α)) (hU : w369767 fun ω α => U α ω)
    (Y : ∀ α, w131897 → ZMod (ST.D α * ST.h ^ 2)) (hY : w369767 fun ω α => Y α ω) :
    w225675 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      w225675 (w.w664843 ST.w121925 (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), w081091 ST.w454187.n (w775606 g (S α) (hi α) (s α) P (s α) k)
      (w775606 g (S α) (hi α) (s α) P (s α) k) + 100 * ST.w454187.e * ST.w454187.T ≤ 2 * z := fun α k =>
    (w403699 ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨w491905 ST.w173335 hs' (fun α => hg α 0) U hU, w491905 ST.w121925 hs' (fun α => hg α 1) Y hY⟩

theorem w721969 (ST : w621322 w sc g S hi q J P s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (w225238 : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (w573381 : ∀ α, Real.log (v α) ≤ z) (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α)) (G : w131897 → ST.w673210)
    (hU : w369767 (v908891 (v908891 X Rx) G)) :
    w225675 ((w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.A.tow058570
              (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ w733106 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      w225675 (w733106 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : w369767 G := w063112.w949131 hU
  have hXR : w369767 (v908891 X Rx) := w063112.w812984 hU
  obtain ⟨hu, hy⟩ := w733925 ST hG
  obtain ⟨ha, hb⟩ := w848227 ST w473158 hf hP hσ hs hs₀ w994217 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := w924398 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := w318486 hq w573381 hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have w886000 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have w663122 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : w225675 (w733106 ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold w733106
    have e1 := w156876
      (w.w664843 ST.w173335 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.w664843 ST.w121925 (fun α => (s α).toNNReal)
        (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • w851296 w.A.tow058570 G)
    have e2 := w156876 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.w664843 ST.w121925 (fun α => (s α).toNNReal)
        (fun α ω => w029214 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [w889675] at e1
    rw [h2] at ha hb
    have w694113 : (s₀ : ℝ) * w225675 (w851296 w.A.tow058570 G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF w663122
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg w663122 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have w033666 := w156876 (w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.A.tow058570
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (w733106 ST s₀ G)
  linarith

end w883580
