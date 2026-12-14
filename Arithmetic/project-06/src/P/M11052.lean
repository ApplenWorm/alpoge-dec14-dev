module

public import P.M29664

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w115140
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

def w922780 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (w510632 n)
theorem w852800 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : w117678 p i ((w922780 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((w922780 p n).apply_symm_apply v) ⟨i, hi⟩
def w729225 (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0) (E : w131897 → Fin n → ZMod p) : W.M.F := w901719 D n γ ((w922780 p n).symm ∘ E)

variable [W.IsDense] (D : v873289 W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
  {E E' : w131897 → Fin n → ZMod p}
omit [W.IsDense] in
theorem w135631 {E : w131897 → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.w173384 (γ i) (fun ω => E ω i) = u i) : w729225 D γ E = w381257 (Finset.range n) u :=
  w660159 fun i hi => (congrArg _ (funext fun ω => w852800 (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem w768523 (hE : w369767 E) : w729225 D (fun _ => 1) E = w851296 W E :=
  (w918709 (w523873 hE _)).trans
    (w715882 (fun _ _ e => congrArg (w922780 p n).symm e) fun _ _ e => (w922780 p n).symm.injective e)
theorem w645238 (hE : w369767 E) : ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (γ i)) → w729225 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (w862102 flat).w381257 fun i hi => ?_⟩
  exact (congrArg (D.w173384 (γ i)) (funext fun ω => w852800 (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem w486928 : w762319 (w729225 (n := n) D γ) :=
  ⟨(w309439 hγ).eqv.comp (w546029 _), fun _ hE => (w309439 hγ).w252960 _ (w523873 hE _)⟩
theorem w174111 (hE : w369767 E) : w729225 D γ (fun ω => -E ω) = w729225 D γ E := by
  refine w135631 D fun i => ?_
  have := D.v791575 (hγ i) ((w834876 (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (w852800 i.2 (E ω)).symm))
include hγ'
theorem w117117 (hE : w369767 E) : w729225 D (γ + γ') E = w729225 D γ E ⊞₂ w729225 D γ' E :=
  (w625531 hγ hγ' 1 (w523873 hE _)).1
theorem w688577 (hE : w369767 (v908891 E E')) : w729225 D γ E ⊞₂ w729225 D γ' E' = w381257 (Finset.range n) fun i =>
    D.w173384 (γ i) (w117678 p i ∘ (w922780 p n).symm ∘ E) ⊞₂ D.w173384 (γ' i) (w117678 p i ∘ (w922780 p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (w523873 hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine w761187 flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.w173384 (γ i)) (funext fun ω => w852800 (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.w173384 (γ' i)) (funext fun ω => w852800 (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem w898593 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (w729225 (n := n) D γ) (w729225 D γ') := fun E E' hE => by
  rw [w688577 D hγ hγ' hE, w688577 D hγ hγ' (w160262 (w298491 hE))]
  refine w660159 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, w852800 hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (w250976.2 ⟨?_, ?_, ?_⟩)
  · exact ((w834876 (E := fun α ω => E ω α)).1 (w812984 hE)).1 _
  · exact ((w834876 (E := fun α ω => E' ω α)).1 (w949131 hE)).1 _
  · exact (w882778 hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem w517400 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (w041845 : ∀ i μ, γ i μ ≤ ϱ) (hE : w369767 (v908891 E E')) :
    w831599 E (w729225 D γ E' ⊞₂ w729225 D γ' fun ω => E ω + E' ω) = w729225 D (γ' ⊓ γ) E := by
  have w322294 : ∀ i, w485894 p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, w485894 p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).v121055 (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, w485894 p ((γ' - γ) i) := fun i => (hγ' i).v121055 (hγ i).1
  have pc : ∀ i, w485894 p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (w485894.const 1).v121055 (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (w041845 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have w698452 : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : w131897 → Fin n → ZMod p, w369767 E →
      w729225 D (ϱ⁻¹ • (γ - γ')) E ⊞₂ w729225 D (1 - ϱ⁻¹ • (γ - γ')) E = w851296 W E := fun E hE => by
    rw [← w117117 D pa pc hE, ac, w768523 D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (δ i)) → ∀ E : w131897 → Fin n → ZMod p, w369767 E →
      w530770 (w729225 D δ E) (w851296 W E) = w530770 (w729225 D δ E) (w729225 D (ϱ⁻¹ • (γ - γ')) E) +
        w530770 (w729225 D δ E) (w729225 D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := w645238 D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : w131897 → Fin n → ZMod p, w369767 E → w729225 D (γ' ⊓ γ) E ⊞₂ w729225 D (γ' - γ) E = w729225 D γ' E := fun E hE => by
    rw [← w117117 D w322294 pb hE, w698452]
  have := w454546 (w486928 D pa) (w486928 D pc) (w486928 D w322294) (w486928 D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.w205776 g), (w486928 D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (w486928 D hγ').w252960 E hE⟩
    (w898593 D pc pc fun _ _ => le_rfl) (w898593 D w322294 w322294 fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (w949131 hE)]
      exact w898593 D w322294 hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => w174111 D w322294 hE) compl (fun E hE => (add _ w322294 E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (w949131 (w082672 hE)), w729225, w729225, ← (w625531 pa pa ϱ (w523873 (w949131 hE) _)).2.1,
      ← (w625531 (γ' := ϱ • ϱ⁻¹ • (γ - γ')) w322294 (fun i => (pa i).smul ϱ) 1 (w523873 (w949131 hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, w729225, w729225, (w625531 pb pa 1 (w523873 hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end w357961.w080701.w115140
