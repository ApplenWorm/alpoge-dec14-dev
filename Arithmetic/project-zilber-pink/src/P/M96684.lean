module
public import P.M71675
public import P.M00757
public import P.M09127
public import P.M46412
public import P.M47067
public import P.M93714
public import P.M59638
public import P.M21605
public import P.M68529
public import P.M34779
public import P.M25131
public import P.M44888
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

namespace w325462

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w056461 (h : v166225 L) : w848504 {x : h.W.M.F | w521195 x} where
  zero := by
    have h0 : w521195 (w851296 h.W (fun _ : w131897 => ())) := w386961 ⟨∅, fun _ _ _ => rfl⟩
    have := (h.toExt.w038301).2.2 0 _ h0
    rwa [w903466.v720974] at this
  smul c x hx := (h.toExt.w038301).2.2 c x hx
  box x hx y hy := (h.toExt.w038301).2.1 x y hx hy

def w750526 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {w052507 : σ → Type}
  [∀ α, Fintype (w052507 α)]

def w185648 (w : w178017 L) (w501155 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (α : σ)
    (p : (∀ α, w778835 w.D (q α)) × (∀ α, w052507 α)) : (𝓞 L ⧸ 𝔫) × (w.D → ℕ) × w052507 α :=
  (Ideal.Quotient.mk 𝔫 (w136914 (w.v072991 w501155) (p.1 α)), w847494 (Ω α) (p.1 α), p.2 α)

theorem w488515 (w : w178017 L) (w501155 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ)
    {E : w131897 → (∀ α, w778835 w.D (q α)) × (∀ α, w052507 α)} (hE : w369767 E) :
    w380137 fun α ω => w185648 w w501155 𝔫 Ω α (E ω) := by
  have h1 : w369767 fun ω α => ((E ω).1 α, (E ω).2 α) := w063112.w523873 hE (w750526 _ _)
  have h2 : w380137 fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((w834876 (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact w908958 h2 fun α (p : w778835 w.D (q α) × w052507 α) =>
    (Ideal.Quotient.mk 𝔫 (w136914 (w.v072991 w501155) p.1), w847494 (Ω α) p.1, p.2)

theorem w183219 (w : w178017 L) (w501155 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0) :
    w762319 (fun E : w131897 → (∀ α, w778835 w.D (q α)) × (∀ α, w052507 α) =>
      w392675 w.W (fun α ω => w185648 w w501155 𝔫 Ω α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => w185648 w w501155 𝔫 Ω α (E ω) := fun α => hE.1.comp (w185648 w w501155 𝔫 Ω α)
    unfold w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (hL α)]
    rfl
  · exact (w056461 w.tov166225).w381257 fun α _ =>
      (w056461 w.tov166225).smul _ _ (w386961 (hE.1.comp (w185648 w w501155 𝔫 Ω α)))

theorem w624269 (w : w178017 L) (w501155 : L ≃ₐ[ℚ] L) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (s : σ → ℝ≥0)
    {E : w131897 → (∀ α, w778835 w.D (q α)) × (∀ α, w052507 α)} (hE : w369767 E) :
    w950391 w.tov166225 (w392675 w.W (fun α ω => w185648 w w501155 𝔫 Ω α (E ω)) s) :=
  w326889 _ (w488515 w w501155 𝔫 Ω hE) s

theorem w154409 (w : w178017 L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, w521195 (u k) ∧ v050344 (Z k) (u k)) :
    w381257 Finset.univ u = w381257 Finset.univ fun i => w381257 Finset.univ fun α => u (α, i) := by
  haveI : w.W.IsDense := w.toExt.w175832
  obtain ⟨K, hK, hmem, -⟩ := w525773 w512847 (x := u) hu
  exact w279415 hK u hmem

theorem w393909 {N k A β T w809109 ε w282358 z δ ζ ϱ : ℝ}
    (hnum : N * k * β / (2 * T) + N * ((w809109 + 1) * (ε * √k) + δ) * ϱ +
      (√N * (ζ + ((w809109 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ ≤ N * k * (β / T + 400 * w809109 * ε * w282358 * √z)) :
    N * (A - k * (β / T) - k * (400 * w809109 * ε * w282358 * √z)) ≤
      N * (A - k * (β / (2 * T)) - ((w809109 + 1) * (ε * √k) + δ) * ϱ) -
        (√N * (ζ + ((w809109 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * ϱ := by
  linear_combination hnum

end w325462

theorem w617316 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L) :
    w354439 L := by
  obtain ⟨c₀, w095606⟩ := w061564 L hH (w381272 hH)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g w080981 w501155 σ _ _ w940100 S w430589 hi w473158 q _ z hq hqz w650175 J R D ε w852486 hR1 w889387 w536993 hε0 w316566 Ω w225238
    w490497 Ps w977467 π 𝔫 hπ s w282358 hs w630804 w631381 N w690640 w205049 w052507 _ _ _ w183414 X Rx hU ν hνs w847432
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have w348897 : 12 ≤ max c₀ 12 := le_max_right _ _
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 ≤ sc.T := by linarith
  have w706041 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ w857782
  have w874779 : sc.T ^ max c₀ 12 ≤ g.β := w080981.1.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans w706041 w874779
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans w706041 w690640
  have w061437 : 1 ≤ N := by exact_mod_cast hN1
  have w358974 : w.w451918 c₀ sc g := w178017.w451918.mono w hc0 w080981
  have w336675 : 1 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have w798550 : w.w809109 ≤ sc.T := le_trans (le_self_pow₀ w336675 (by norm_num)) w080981.2.2.2
  have w056306 : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ w857782 hc0
  have w650299 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ w320978 hc0
  have w190203 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left w650299 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      exact le_trans h0 (Nat.cast_nonneg _)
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
    · exact (Ext.IsRat.v665726).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.v377735 (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold w178017.v377735
        rw [Finset.univ_eq_empty, w199003]
      rw [h0, dist_self]
      have h4 : 0 ≤ 4 * w.w809109 * (ε + 1 / sc.T) := by
        have : 0 ≤ 1 / sc.T := by positivity
        have : 0 ≤ ε + 1 / sc.T := by linarith
        positivity
      exact mul_nonneg h4 (Real.sqrt_nonneg _)
    · rw [w713359 w.tov166225 ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have w578897 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have w333658 : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have w094685 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w094685)) (hqz α)
  have w052336 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ w857782 (by omega)) w690640
  set sM : v921748 L → ℝ := fun p => min (w282358 p) (g.β * sc.T) with w313750
  have w783743 : ∀ p, 0 ≤ sM p := fun p => le_min (w631381 p) (by linarith)
  have w312512 : ∀ p, sM p ≤ g.β * sc.T := fun p => min_le_right _ _
  have w157078 : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (w630804 α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; linarith
    · exact h0.2
  let w672854 : (w131897 → ∀ α, w778835 w.D (q α)) → w.W.M.F := fun E => w.v377735 J fun α ω => E ω α
  let tt : v921748 L → (w131897 → (∀ α, w778835 w.D (q α)) × (∀ α, w052507 α)) → w.W.M.F := fun p E =>
    w392675 w.W (fun α ω => w325462.w185648 w w501155 (𝔫 p) Ω α (E ω)) fun α => (s α p).toNNReal
  let γ : v921748 L → ℝ := fun p => ∑ α, ((S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : v921748 L → ℝ := fun p => 10 * sM p * Real.sqrt (k * z)
  have w036682 : ∀ p : v921748 L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (w131897 → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, w369767 G → w521195 (r G)) ∧ (p ∈ Ps → ∀ (E : w131897 → ∀ α, w778835 w.D (q α))
        (E' : w131897 → ∀ α, w052507 α) (G : w131897 → Θ), w369767 (v908891 (v908891 E E') G) →
        γ p ≤ (w.v485645 p).b (w672854 E) ((w.v485645 p).v885041 (tt p (v908891 E E') ⊞₂ r G)) ∧
        w225675 (tt p (v908891 E E') ⊞₂ r G) ≤ ϱ p ∧ w225675 (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, w452736, w420040, w004599, w577662, w761613, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := by
        have w713276 : Ideal.absNorm (𝔫 p) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr w713276
      have hrp : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
        Real.one_le_rpow hA1 (by positivity)
      have w510773 : ∀ α, sc.T ^ c₀ * (Ideal.absNorm (𝔫 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α :=
        fun α => le_trans (mul_le_mul_of_nonneg_right w056306 (by positivity)) (hnorm α)
      have w863400 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α =>
        le_trans (le_mul_of_one_le_right (pow_nonneg w404670 _) hrp) (w510773 α)
      obtain ⟨Θ, w674330, w399631, r, hr, hr0, hm⟩ := w095606 w sc g w358974 w501155 σ w940100 S w430589 hi w473158 q z w190203 hqz w650175 J Ω
        w225238 w863400 w972008 p (w977467 p hp) (π p) hι w452736 w420040 w004599 (𝔫 p) w577662 w761613 w510773 (fun α => s α p) (sM p)
        (fun α => hs α p) (fun α => w157078 α p) (w783743 p) (w312512 p) w052507 w183414
      exact ⟨Θ, w674330, w399631, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun g' _ _ => w834850 g',
        fun _ _ => (w325462.w056461 w.tov166225).zero, fun h => absurd h hp⟩
  choose Θ w768789 iN r hr hr0 hm using w036682
  let _ : ∀ p, Fintype (Θ p) := w768789
  have _ : ∀ p, Nonempty (Θ p) := iN
  let w220291 : Fin N → w131897 → ∀ α, w778835 w.D (q α) := fun i ω α => X (α, i) ω
  let w287636 : Fin N → w131897 → ∀ α, w052507 α := fun i ω α => Rx (α, i) ω
  let w240417 : (∀ k : σ × Fin N, w778835 w.D (q k.1) × w052507 k.1) ≃
      (Fin N → (∀ α, w778835 w.D (q α)) × (∀ α, w052507 α)) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : w369767 fun ω i => (w220291 i ω, w287636 i ω) := w063112.w523873 hU w240417
  have w399732 := (w834876 (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have w123109 : ∀ k, w369767 (X k) := fun k => ((w250976 (E := X k) (E' := Rx k)).1 (w399732.1 k)).1
  have w247376 : ∀ p ∈ Ps, ν.n p = (w.v485645 p).v885041 (w381257 Finset.univ fun i => tt p (v908891 (w220291 i) (w287636 i))) := by
    intro p hp
    rw [w847432 p hp]
    congr 1
    refine w325462.w154409 w w399732.2 _ fun k => ⟨?_, ?_⟩
    · exact (w325462.w056461 w.tov166225).smul _ _ (w386961 ((w399732.1 k).1.comp
        fun pr : w778835 w.D (q k.1) × w052507 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (w136914 (w.v072991 w501155) pr.1), w847494 (Ω k.1) pr.1, pr.2)))
    · refine (w140289 _).1.smul _ _ ((w866599 ((w399732.1 k).1.comp
        fun pr : w778835 w.D (q k.1) × w052507 k.1 =>
          (Ideal.Quotient.mk (𝔫 p) (w136914 (w.v072991 w501155) pr.1), w847494 (Ω k.1) pr.1, pr.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have w363308 : w.v377735 (fun k : σ × Fin N => J k.1) X = w381257 Finset.univ fun i => w672854 (w220291 i) := by
    refine w325462.w154409 w w399732.2 _ fun k => ⟨(J k.1).w252960 (X k) (w123109 k), ?_⟩
    exact ((J k.1).fix (X k) (w123109 k)).mono fun ω ω' e => congrArg Prod.fst e
  have w913280 : Eqv w672854 := by
    intro g' E hE
    show g' • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w093033]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((w834876 (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have w608411 : ∀ E, w369767 E → w521195 (w672854 E) := fun E hE =>
    (w325462.w056461 w.tov166225).w381257 fun α _ =>
      (J α).w252960 _ ((w834876 (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by
    have : (0 : ℝ) < N * sc.T ^ 5 := mul_pos (by linarith) (pow_pos (by linarith) _)
    positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) (pow_pos (by linarith) _))]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ w857782
    nlinarith
  have w396909 : 0 ≤ 2 * √sc.T * k := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  obtain ⟨y, hy1, hy2, w722886⟩ := v467792 w (w448696 w.tov166225) Θ Ps w672854 w913280 w608411 (R := R) (D := D)
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1
    (fun E hE => w852486 (fun α ω => E ω α) hE) (fun E hE => w066774 w sc w501155 J (fun α ω => E ω α) hE) tt
    (fun p => w325462.w183219 w w501155 (𝔫 p) Ω _) (fun p E hE => w325462.w624269 w w501155 (𝔫 p) Ω _ hE)
    r hr hr0 γ ϱ (fun p hp E E' G hG => (hm p hp E E' G hG).1) (fun p hp E E' G hG => (hm p hp E E' G hG).2)
    w061437 w220291 w287636 hUs ν hνs w247376
  obtain ⟨m1, w066881, w894543, w258653⟩ := w293290 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) (w809109 := w.w809109) hN1 hR1 w879478 w336675 w798550 w465659 w578897 hε0 rfl
  have w194551 : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ w288474 w348897
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ w331045 w348897
  have hper : ∀ p ∈ Ps, w.w866283 p * ((N : ℝ) * ∑ α, ((S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
      400 * w.w809109 * ε * w282358 p * Real.sqrt z)) ≤ w.w866283 p * (N * (γ p - ((w.w809109 + 1) * (ε * √k) +
        1 / (N * sc.T ^ 5)) * ϱ p) - (√N * (2 * √sc.T * k + ((w.w809109 + 1) * (ε * √k) + 1 / (N * sc.T ^ 5))) +
          32 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ p) := by
    intro p _
    have hwt : 0 ≤ w.w866283 p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hnum := w517461 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (w282358 := w282358 p) (δ := 1 / (N * sc.T ^ 5)) (w809109 := w.w809109) w879478 w336675 w798550 w578897 w940100
      w333658 w650175 hε0 w316566 w052336 w205049 w396909 le_rfl (w631381 p) rfl
    have e1 : ∑ α, ((S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T - 400 * w.w809109 * ε * w282358 p * Real.sqrt z) =
        ∑ α, (S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / sc.T) -
          k * (400 * w.w809109 * ε * w282358 p * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ p = ∑ α, (S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have w694113 : ϱ p = 10 * min (w282358 p) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, w694113]
    exact mul_le_mul_of_nonneg_left (w325462.w393909 hnum) hwt
  have hsum := Finset.sum_le_sum hper
  refine ⟨y, hy1.mono (m1.trans w194551) (by linarith), ?_, ?_⟩
  · rw [w363308]
    exact hy2.trans w258653
  · have w586233 : (N : ℝ) * (D - ∑ p ∈ Ps, w.w866283 p * ∑ α, ((S α).w464261 (hi α) (s α p) (p.1.P : ℕ) -
        g.β / sc.T - 400 * w.w809109 * ε * w282358 p * Real.sqrt z)) = N * D - ∑ p ∈ Ps, w.w866283 p *
          ((N : ℝ) * ∑ α, ((S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
            400 * w.w809109 * ε * w282358 p * Real.sqrt z)) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [w586233]
    linarith

end w883580.Field.v690086
