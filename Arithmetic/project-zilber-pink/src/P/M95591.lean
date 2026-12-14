module

public import P.M30425

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w510632 w834876)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w115140
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

def w922780 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (w510632 n)

theorem w852800 {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    w117678 p i ((w922780 p n).symm v) = v ⟨i, hi⟩ := by
  simpa [w922780] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (w510632 (p := p) n) v) ⟨i, hi⟩

private theorem w541747 (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0) (E : w131897 → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.w173384 (γ i) (w117678 p i ∘ (w922780 p n).symm ∘ E) = D.w173384 (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => w852800 hi _)

def w729225 (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0) (E : w131897 → Fin n → ZMod p) : W.M.F :=
  w901719 D n γ ((w922780 p n).symm ∘ E)

variable [W.IsDense] (D : v873289 W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i))
  (hγ' : ∀ i, w485894 p (γ' i)) {E E' : w131897 → Fin n → ZMod p}

omit [W.IsDense] in
theorem w135631 {E : w131897 → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.w173384 (γ i) (fun ω => E ω i) = u i) :
    w729225 D γ E = w381257 (Finset.range n) u :=
  w660159 fun i hi => (w541747 D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem w768523 (hE : w369767 E) : w729225 D (fun _ => 1) E = w851296 W E := by
  rw [w729225, w918709 (D := D) (hE.comp (w546029 _))]
  unfold w851296; congr 2; ext a b; exact (w922780 p n).symm.injective.eq_iff

theorem w645238 (hE : w369767 E) : ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (γ i)) → w729225 D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, w209780, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, w209780, fun γ hγ => (w862102 w209780).w381257 fun i hi =>
    (w541747 D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem w486928 : w762319 (w729225 (n := n) D γ) := by
  have h := w309439 (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (w546029 _), fun _ hE => h.w252960 _ (hE.comp (w546029 _))⟩

theorem w174111 (hE : w369767 E) : w729225 D γ (fun ω => -E ω) = w729225 D γ E := by
  have hc := ((w834876 (E := fun α ω => E ω α)).1 hE).1
  refine w660159 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [w541747 D γ _ hi, w541747 D γ _ hi]
  simpa [neg_one_mul] using D.v791575 (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem w117117 (hE : w369767 E) : w729225 D (γ + γ') E = w729225 D γ E ⊞₂ w729225 D γ' E :=
  (w625531 (D := D) hγ hγ' 0 (hE.comp (w546029 _))).1

theorem w688577 (hE : w369767 (v908891 E E')) : w729225 D γ E ⊞₂ w729225 D γ' E' = w381257 (Finset.range n) fun i =>
    D.w173384 (γ i) (w117678 p i ∘ (w922780 p n).symm ∘ E) ⊞₂
      D.w173384 (γ' i) (w117678 p i ∘ (w922780 p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → w131897 → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : w369767 fun ω α => F α ω := by
    convert hE.comp
      (w546029 (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, w209780, mem, -, -⟩ := D.flat hF
  refine w761187 w209780 (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [w541747 D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [w541747 D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem w898593 (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (w729225 (n := n) D γ) (w729225 D γ') := by
  intro E E' hE
  have w512847 : w369767 fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (w546029 (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((w834876 (E := fun α ω => (E ω α, E' ω α))).1 w512847).1
  rw [w688577 D hγ hγ' (w160262 (w298491 hE)), w688577 D hγ hγ' hE]
  refine w660159 fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [w541747 D γ _ hi, w541747 D γ' _ hi, w541747 D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem w517400 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (w041845 : ∀ i μ, γ i μ ≤ ϱ) (hE : w369767 (v908891 E E')) :
    w831599 E (w729225 D γ E' ⊞₂ w729225 D γ' fun ω => E ω + E' ω) = w729225 D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have w016052 : ∀ i, w485894 p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, w485894 p ((γ' - δ) i) := fun i => (hγ' i).v121055 (w016052 i).1
  have w605533 : ∀ i, w485894 p ((γ - δ) i) := fun i => (hγ i).v121055 (w016052 i).1
  have pa : ∀ i, w485894 p (α i) := fun i => (w605533 i).smul ϱ⁻¹
  have pc : ∀ i, w485894 p ((1 - α) i) := fun i => (w485894.const 1).v121055 (pa i).1
  have w745764 := w949131 hE
  have w651116 : ∀ u : w131897 → Fin n → ZMod p, w369767 u →
      w729225 D γ' u = w729225 D δ u ⊞₂ w729225 D (γ' - δ) u := fun u hu => by
    rw [← w117117 D w016052 pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have w180622 : w729225 D γ E' = w729225 D δ E' ⊞₂ ϱ • w729225 D α E' := by
    have hs : ϱ • w729225 D α E' = w729225 D (ϱ • α) E' :=
      (w625531 (D := D) pa pa ϱ (w745764.comp (w546029 _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← w117117 D w016052 w605533 w745764]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : w131897 → Fin n → ZMod p) (hu : w369767 u) : w729225 D α u ⊞₂ w729225 D (1 - α) u = w851296 W u := by
    rw [← w117117 D pa pc hu, ← w768523 D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (w041845 i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [w180622, w651116 _ (w949131 (w082672 hE))]
  refine w454546 (w486928 D pa) (w486928 D pc) (w486928 D w016052) (w486928 D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (w898593 D pc pc fun _ _ => le_rfl)
    (w898593 D w016052 w016052 fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => w174111 D w016052 hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← w651116 _ hu, ← w651116 _ (hu.w205776 g)]; exact (w486928 D hγ').eqv g u hu
  · rw [← w651116 _ hu]; exact (w486928 D hγ').w252960 u hu
  · dsimp only; rw [← w651116 _ (w949131 hu)]; exact w898593 D w016052 hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, w209780, m⟩ := w645238 D hu
    rw [← compl u hu]; exact (w209780.add _ (m _ pa) _ (m _ pc) _ (m _ w016052)).le
  · obtain ⟨𝒦, w209780, m⟩ := w645238 D hu
    rw [← compl u hu, w209780.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (w625531 (D := D) (j := n) pb pa 0 (hu.comp (w546029 (w922780 p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change w530770 (w729225 D (γ' - δ) u) (w729225 D α u) = 0 at this
    rw [this, zero_add]

end w357961.w534253.w357961.w080701.w115140
