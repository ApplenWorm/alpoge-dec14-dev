module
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
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.w006080.mono {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → w131897 → ℤ} {R R' B B' e e' : ℝ} (h : w.w006080 ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e') :
    w.w006080 ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem w178017.w463243.mono {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → w131897 → ℤ} {B B' e e' : ℝ} (h : w.w463243 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.w463243 ω S n a V B' e' := by
  exact w178017.w006080.mono h le_rfl hB he

theorem w178017.w194635 (w : w178017) (ω : v052466) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → w131897 → ℤ) :
    w.w463243 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (IsRat.v665726 w.w727006).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have hz : w.v896483 P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.w469567 P h7 hE.1
  rw [hz, ← w225675, (w194888 P 0).2, w986523]

private theorem w179368 {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → w131897 → ZMod m} {V : σ → w131897 → ℤ}
    (hV : ∀ α, Loc (V α)) (g : w328301) (h : w098394 τ E fun α => w205776 g (V α)) :
    w098394 τ (fun α => w205776 g⁻¹ (E α)) V := by
  refine ⟨h.1.w205776 g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w398963 m (w205776 g (V α)) o := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, w513829⟩ := (hV α).w205776 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : w205776 g (V α) o = w205776 g (V α) o' :=
      w513829 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [w398963, h1, h2]
  have e : (fun o => w205776 g⁻¹ (E α) o ≠ w398963 m (V α) o) =
      w205776 g⁻¹ (fun o => E α o ≠ w398963 m (w205776 g (V α)) o) := by
    conv_lhs => rw [← w063112.w099624 g⁻¹ (V α), inv_inv]
    rfl
  rw [e, w428642 g⁻¹ hA]
  exact h.2 α

theorem w178017.w463243.move {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {V : σ → w131897 → ℤ} (hV : ∀ α, Loc (V α)) {B e : ℝ} (h : w.w463243 ω S n a V B e) (g : w328301) :
    w.w463243 ω S n a (fun α => w205776 g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨g • y, f, IsRat.g w.w727006 hy g, hf, hs, fun P hP E hE => ?_⟩
  have w745764 := w179368 hV g hE
  have hm : g • w.v896483 P n (a P) (fun α => w205776 g⁻¹ (E α)) = w.v896483 P n (a P) E := by
    rw [w.w989791 P (ω.w899016 P hP) (hst.1 P hP).1 g w745764.1]
    simp only [w063112.w099624]
  rw [w484024, ← hm, _root_.dist_smul]
  exact hd P hP _ w745764

theorem w178017.w249892 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → w131897 → ZMod (q α)}
    (hX : w369767 fun o α => X α o) {B e : ℝ} (h : w.w463243 ω S n a (fun α => w136914 (X α)) B e) :
    w.v753664 ω S n a q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := w369767.conj hX hX'
  have hV : ∀ α, Loc (w136914 (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      unfold w136914
      rw [h']⟩
  have key := w178017.w463243.move hst hV h g
  have e : (fun α => w136914 (X' α)) = fun α => w205776 g (w136914 (X α)) := by
    funext α
    have hx : X' α = fun o => (w205776 g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem w178017.w463243.v182645 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n a) {V : σ → w131897 → ℤ} {B e : ℝ} (h : w.w463243 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.w463243 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have w636585 : w098394 (v918804 S) (fun α => E (eq α)) V :=
    ⟨w369767.v182645 hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.v896483 P n (a P ∘ eq.symm) E = w.v896483 P n (a P) fun α => E (eq α) := by
    rw [w.w220655 P h7, w.w220655 P h7]
    congr 1
    obtain ⟨ℒ, w900957, hmem, -, -⟩ := (w.sys P h7).w500293 (E := fun α o => E α o) hE.1
    have hu : ∀ α', w255659 (w.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.w616143 _ ((hst.1 P hP).1 _))
    unfold Cone.v896483
    rw [← Finset.map_univ_equiv eq, w900957.w200271 eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ w636585

theorem w178017.w463243.v563462 {w : w178017} {ω : v052466} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (w863463 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} {B e : ℝ} (h : w.w463243 ω S₁ n a V B e) :
    w.w463243 ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : v918804 S ≤ v918804 S₁ := by
    unfold v918804
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) w863463
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 w863463 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end w883580
