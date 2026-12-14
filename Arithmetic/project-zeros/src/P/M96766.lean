module

public import P.M27847
public import P.M66763
public import P.M76414
public import P.M26885
public import P.M44888
public import P.M25890
public import P.M63565
public import P.M47067
public import P.M30268
public import P.M01095
public import P.M95100
public import P.M51289
public import P.M87397

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

private theorem w906089 (w : w178017) : w595660 w.A :=
  fun ℓ _ _ hx hx' => w153343 w.exact ℓ hx hx'

private def w750526 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def w185648 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem w488515 (Ω : σ → ℕ) (P : ℕ) {E : w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : w369767 E) : w380137 fun α ω => w185648 Ω P α (E ω) := by
  have h1 : w369767 fun ω α => ((E ω).1 α, (E ω).2 α) := w063112.w523873 hE (w750526 _ _)
  have h2 : w380137 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((w834876 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact w908958 h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem w183219 (A : v746865) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    w762319 (fun E : w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      w392675 A.tow058570 (fun α ω => w185648 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => w185648 Ω P α (E ω) := fun α => hE.1.comp (w185648 Ω P α)
    unfold w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (hL α)]
    rfl
  · exact w755866 A.prod (w163679 (fun α => hE.1.comp (w185648 Ω P α)) s)

private theorem w624269 (A : v746865) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : w369767 E) :
    w950391 A (w392675 A.tow058570 (fun α ω => w185648 Ω P α (E ω)) s) :=
  w532403.w326889 _ (w488515 Ω P hE) s

private theorem w154409 (w : w178017) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).v463997 = 0 ∧ v050344 (Z k) (u k)) :
    w381257 Finset.univ u = w381257 Finset.univ fun i => w381257 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := w525773 w512847 (x := u) fun k => ⟨w755866 w.A.prod (hu k).1, (hu k).2⟩
  exact w279415 hK u hmem

theorem w617316 (h : w416668) : w354439 := by
  obtain ⟨c₀, w095606⟩ := w061564 h (w381272 h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g w080981 σ _ _ w940100 S w430589 hi w473158 q _ z hq hqz w650175 J R D ε w852486 hR1 w889387 w536993 hε0 w316566 Ω w225238 w903043 w490497
    Ps w977467 s w282358 hs w630804 w631381 N w690640 w205049 v _ w483633 X Rx hU ν hνs w847432
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have w348897 : 12 ≤ max c₀ 12 := le_max_right _ _
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w706041 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ w857782
  have w874779 : sc.T ^ max c₀ 12 ≤ g.β := w080981.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans w706041 w874779
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans w706041 w690640
  have w061437 : 1 ≤ N := by exact_mod_cast hN1
  have w358974 : w111917 c₀ sc g := w111917.mono hc0 w080981
  have w056306 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ w857782 hc0
  have w650299 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ w320978 hc0
  have w190203 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left w650299 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have w863400 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans w056306 (w903043 α)
  have w972008 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left w056306 (Nat.cast_nonneg _)) (w490497 α)
  have w288474 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 w857782
  have w465659 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans w879478 sc.w935568
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have w831488 : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) w465659)]
    exact w465659
  have w331045 : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le w288474 w831488
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := w839363.v479103 w w852486
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.v665726 w.w727006).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.v377735 (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold w178017.v377735
        rw [Finset.univ_eq_empty, w199003]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.w664959 ν 0 = 0 := by
        unfold v622112.w664959
        rw [v622112.w379477, Finset.sum_eq_zero fun ℓ _ => by rw [w877358.w384365, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have w578897 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have w333658 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have w094685 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg w094685) (hqz α)
  have w052336 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ w857782 (by omega)) w690640
  set sM : Nat.Primes → ℝ := fun P => min (w282358 P) (g.β * sc.T) with w313750
  have w783743 : ∀ P, 0 ≤ sM P := fun P => le_min (w631381 P) (by positivity)
  have w312512 : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have w157078 : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (w630804 α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let w672854 : (w131897 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.v377735 J fun α ω => E ω α
  let tt : Nat.Primes → (w131897 → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    w392675 w.A.tow058570 (fun α ω => w185648 Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).w464261 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have w036682 : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (w131897 → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, w369767 G → (r G).v463997 = 0) ∧ (P ∈ Ps → ∀ (E : w131897 → ∀ α, ZMod (q α))
        (E' : w131897 → ∀ α, Fin (v α)) (G : w131897 → Θ), w369767 (v908891 (v908891 E E') G) →
        γ P ≤ (w.A.pl P).b (w672854 E) ((w.A.pl P).v885041 (tt P (v908891 E E') ⊞₂ r G)) ∧
        w225675 (tt P (v908891 E E') ⊞₂ r G) ≤ ϱ P ∧ w225675 (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, w674330, w399631, r, hr, hr0, hm⟩ := w095606 w sc g w358974 σ w940100 S w430589 hi w473158 q z w190203 hqz w650175 J Ω w225238
        w863400 w972008 P (w977467 P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => w157078 α P) (w783743 P)
        (w312512 P) v w483633
      exact ⟨Θ, w674330, w399631, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, w674330, w399631, r, hr, hr0, -⟩ := w095606 w sc g w358974 σ w940100 S w430589 hi w473158 q z w190203 hqz w650175 J Ω w225238
        w863400 w972008 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => w157078 α P)
        (w783743 P) (w312512 P) v w483633
      exact ⟨Θ, w674330, w399631, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ w768789 iN r hr hr0 hm using w036682
  let _ : ∀ P, Fintype (Θ P) := w768789
  have _ : ∀ P, Nonempty (Θ P) := iN
  let w220291 : Fin N → w131897 → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let w287636 : Fin N → w131897 → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let w240417 : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : w369767 fun ω i => (w220291 i ω, w287636 i ω) := w063112.w523873 hU w240417
  have w399732 := (w834876 (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have w123109 : ∀ k, w369767 (X k) := fun k => ((w250976 (E := X k) (E' := Rx k)).1 (w399732.1 k)).1
  have w247376 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun i => tt P (v908891 (w220291 i) (w287636 i))) := by
    intro P hP
    rw [w847432 P hP]
    congr 1
    refine w154409 w w399732.2 _ fun k => ⟨?_, ?_⟩
    · exact ((w690848 (A := w.A) ((w399732.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).w745794
    · refine (w140289 _).1.smul _ _ ((w866599 ((w399732.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have w363308 : w.v377735 (fun k : σ × Fin N => J k.1) X = w381257 Finset.univ fun i => w672854 (w220291 i) := by
    refine w154409 w w399732.2 _ fun k => ⟨(J k.1).mean (X k) (w123109 k), ?_⟩
    exact ((J k.1).fix (X k) (w123109 k)).mono fun ω ω' e => congrArg Prod.fst e
  have w913280 : Eqv w672854 := by
    intro g' E hE
    show g' • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w093033]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((w834876 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have w608411 : ∀ E, w369767 E → (w672854 E).v463997 = 0 := fun E hE =>
    w.w648343 Finset.univ _ fun α _ => (J α).mean _ ((w834876 (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ w857782
    nlinarith
  obtain ⟨y, hy1, hy2, w722886⟩ := v467792 w (w906089 w) Θ Ps w672854 w913280 w608411 (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => w852486 (fun α ω => E ω α) hE)
    (fun E hE => w066774 w sc J (fun α ω => E ω α) hE) tt (fun P => w183219 w.A Ω P _)
    (fun P E hE => w624269 w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) w061437 w220291 w287636 hUs ν hνs w247376
  obtain ⟨m1, w066881, w894543, w258653⟩ := w293290 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 w879478 w465659 w578897 hε0 rfl
  have w194551 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ w288474 w348897
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ w331045 w348897
  have w827248 : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).w464261 (hi α) (s α P) P - g.β / sc.T -
      100 * ε * w282358 P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have w463900 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := w517461 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (w282358 := w282358 P) (δ := 1 / (N * sc.T ^ 5)) w879478 w578897 w940100 w333658 w650175 hε0 w316566 w052336 w205049
      (by positivity) le_rfl (w631381 P) rfl
    have e1 : ∑ α, ((S α).w464261 (hi α) (s α P) P - g.β / sc.T - 100 * ε * w282358 P * Real.sqrt z) =
        ∑ α, (S α).w464261 (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * w282358 P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).w464261 (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have w694113 : ϱ P = 10 * min (w282358 P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, w694113]
    have w660186 : (N : ℝ) * (∑ α, (S α).w464261 (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * w282358 P * Real.sqrt z)) ≤ N * (∑ α, (S α).w464261 (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (w282358 P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (w282358 P) (g.β * sc.T) * √(k * z)) := by
      have w033666 : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have w574061 : (N : ℝ) * k * (g.β / sc.T + 100 * ε * w282358 P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * w282358 P * √z)) := by ring
      have w727708 : (N : ℝ) * (ε * √k) * (10 * min (w282358 P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (w282358 P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).w464261 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * w282358 P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).w464261 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * w282358 P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w660186 w463900
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans w194551) (by linarith), ?_, ?_⟩
  · rw [w363308]
    exact hy2.trans w258653
  · linarith

end w883580
