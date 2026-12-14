module
public import P.M95510
public import P.M00286
public import P.M08896
public import P.M49943
import P.M52599
import P.M08107

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.w006080.mono {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → w131897 → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.w006080 ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.w006080 ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem w178017.w463243.mono {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → w131897 → 𝓞 L} {B B' e e' : ℝ} (h : w.w463243 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.w463243 ω S n a V B' e' := by
  exact w883580.Field.v690086.w178017.w006080.mono (w := w) h le_rfl hB he

theorem w178017.w194635 (w : w178017 L) (ω : v052466) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → w131897 → 𝓞 L) :
    w.w463243 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (show w.IsRat (0 : w.W.M.F) 0 0 from Ext.IsRat.v665726 ..).mono (pow_nonneg hS 3) le_rfl,
    fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have hz : w.v886128.v896483 P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.v886128.w469567 P h7 hE.1
  rw [hz]
  show w225675 (w.v040221 P 0) ≤ 0
  unfold w178017.v040221
  split_ifs with hSp
  · rw [(w.w194888 _ 0).2, w986523]
  · rw [w986523]

private theorem w179368 (w : w178017 L) {P : Nat.Primes} {n : ℕ} {τ : ℝ}
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} {V : σ → w131897 → 𝓞 L} (hV : ∀ α, Loc (V α)) (g : w328301)
    (h : w.w098394 P n τ E fun α => w205776 g (V α)) : w.w098394 P n τ (fun α => w205776 g⁻¹ (E α)) V := by
  refine ⟨h.1.w205776 g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w.w293067 P n (w205776 g (V α) o) := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, w513829⟩ := (hV α).w205776 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : w205776 g (V α) o = w205776 g (V α) o' :=
      w513829 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => w205776 g⁻¹ (E α) o ≠ w.w293067 P n (V α o)) =
      w205776 g⁻¹ (fun o => E α o ≠ w.w293067 P n (w205776 g (V α) o)) := by
    conv_lhs => rw [← w063112.w099624 g⁻¹ (V α), inv_inv]
    rfl
  rw [e, w428642 g⁻¹ hA]
  exact h.2 α

theorem w178017.w463243.move {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) (hω : w.w231743 ω) {V : σ → w131897 → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.w463243 ω S n a V B e) (g : w328301) : w.w463243 ω S n a (fun α => w205776 g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.v481252 g y, f, hy.v481252 g, hf, hs, fun P hP E hE => ?_⟩
  have hSp : P ∈ w.w467740 := hω hP
  have w745764 := w179368 w hV g hE
  have hm : g • w.v886128.v896483 P n (a P) (fun α => w205776 g⁻¹ (E α)) = w.v886128.v896483 P n (a P) E := by
    rw [w.v886128.w989791 P (ω.w899016 P hP) (hst.1 P hP).1 g w745764.1]
    simp only [w063112.w099624]
  have hr : w.v040221 P (w.W.v481252 g y) = g • w.v040221 P y := by
    unfold w178017.v040221
    rw [dif_pos hSp, dif_pos hSp, v166225.w925127]
    rfl
  rw [hr, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ w745764)

theorem w178017.w249892 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) (hω : w.w231743 ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) {B e : ℝ}
    (h : w.w463243 ω S n a (fun α => w.w623945 β (X α)) B e) : w.v753664 ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := w369767.conj hX hX'
  have hV : ∀ α, Loc (w.w623945 β (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      show w136914 (w.v072991 β) (X α o) = w136914 (w.v072991 β) (X α o')
      rw [h']⟩
  have key := w178017.w463243.move hst hω hV h g
  have e : (fun α o => w136914 (w.v072991 β) (X' α o)) = fun α => w205776 g (w.w623945 β (X α)) := by
    funext α
    have hx : X' α = fun o => (w205776 g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem w178017.w463243.v182645 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {V : σ → w131897 → 𝓞 L} {B e : ℝ} (h : w.w463243 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.w463243 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have w636585 : w.w098394 P n (v918804 S) (fun α => E (eq α)) V :=
    ⟨w369767.v182645 hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.v886128.v896483 P n (a P ∘ eq.symm) E = w.v886128.v896483 P n (a P) fun α => E (eq α) := by
    rw [w.v886128.w220655 P h7, w.v886128.w220655 P h7]
    congr 1
    obtain ⟨ℒ, w900957, hmem, -, -⟩ := (w.v886128.sys P h7).w500293 (E := fun α o => E α o) hE.1
    have hu : ∀ α', w255659 (w.v886128.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.w616143 _ ((hst.1 P hP).1 _))
    unfold Cone.v896483
    rw [← Finset.map_univ_equiv eq, w900957.w200271 eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ w636585

theorem w178017.w463243.v563462 {w : w178017 L} {ω : v052466} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (w863463 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} {B e : ℝ} (h : w.w463243 ω S₁ n a V B e) :
    w.w463243 ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : v918804 S ≤ v918804 S₁ := by
    unfold v918804
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) w863463
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 w863463 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end w883580.Field.v690086
