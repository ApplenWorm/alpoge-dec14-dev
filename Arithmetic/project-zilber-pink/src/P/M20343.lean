module

public import P.M29795
public import P.M94857

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w695525
open _root_.w357961 _root_.w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w108402 (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then w609296 η l else 0
def w157507 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, w609296 η l

theorem w766684 : w485894 p 0 := w485894.const 0
theorem w735187 : w485894 p 1 := w485894.const 1
theorem w093637 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, w485894 p (γ i)) :
    w485894 p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (w485894 p) (fun _ _ => w485894.add) w766684 h
theorem w902644 (l : ℝ) (j i : ℕ) : w485894 p (w108402 η l j i) := by
  unfold w108402
  split_ifs
  exacts [w856684 η l, w766684]
theorem w077428 : w485894 p (w157507 η Λ) :=
  w735187.v121055 (w093637 (p := p) fun l _ => w856684 η l).1
theorem w386194 (l μ : ℝ) : w609296 η l μ * w609296 η l μ = w609296 η l μ := by
  by_cases h : μ ∈ w247121 η l <;> simp [w609296, h]
theorem w343855 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : w609296 η l μ * w157507 η Λ μ = 0 := by
  by_cases h : μ ∈ w247121 η l
  · simpa [w609296, w157507, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (w609296 η · μ)) (fun _ _ => zero_le) hl
  · simp [w609296, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l')
include hd
theorem w258770 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ w247121 η l)
    (hμ' : μ ∈ w247121 η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem w859693 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    w609296 η l μ * w609296 η l' μ = 0 := by
  by_cases h : μ ∈ w247121 η l
  · have h' : μ ∉ w247121 η l' := fun h' => e (w258770 hd hl hl' h h')
    simp [w609296, h']
  · simp [w609296, h]
theorem w804273 : ∑ l ∈ Λ, w609296 η l + w157507 η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ w247121 η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [w609296, hμ] using w859693 hd hl hl' e.symm μ]
      simp [w609296, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [w609296] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem w775807 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) : w369767 fun ω (q : σ × Fin n) => w117678 p q.2 (E q.1 ω) :=
  hE.comp (w546029 (((Equiv.refl σ).arrowCongr (.ofBijective _ (w510632 n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def w604208 (E : w131897 → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, w485894 p (γ i)) ∧ y = w901719 D n γ E}

theorem w273397 : w647302 D n η Λ = w901719 D n fun _ => w157507 η Λ := rfl
theorem w057658 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : w131897 → ZMod (p ^ n)) :
    w901719 D n γ E = w901719 D n γ' E :=
  w660159 fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
include hE
theorem w158565 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, w485894 p (γ i)) (c : ℝ≥0) :
    w901719 D n (c • γ) E = c • w901719 D n γ E :=
  (w625531 h h c hE).2.1
theorem w217297 : w901719 D n 0 E = 0 := by
  simpa [w903466.v720974] using w158565 (D := D) hE (fun _ => w766684) 0
theorem w770315 : w062227 (w604208 D E) := by
  obtain ⟨𝒦, w209780, mem, -⟩ :=
    D.flat (E := fun i : Fin n => w117678 p i ∘ E)
      (hE.comp (w546029 (.ofBijective _ (w510632 n))))
  refine w209780.w703836 ⟨⟨0, fun _ => w766684, (w217297 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (w158565 hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (w625531 hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact w209780.w298875 fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem w218713 {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, w485894 p (γ q i)) :
    w381257 s (fun q => w901719 D n (γ q) E) = w901719 D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := w770315 (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (w217297 (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, w485894 p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact w093637 fun q _ => h q i
    rw [w665105 hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((w625531 (h a) hs 0 hE).1).symm
theorem w335412 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) :
    w530770 (w901719 D n (w108402 η l j) E) (w901719 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((w609296 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(w625531 (D := D) (fun i => w902644 l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [w108402, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [w108402, Finset.mem_range.not.1 hi]
omit hE in
theorem w172837 {l : ℝ} (h : w478944 p η l) : ∫ μ, (w609296 η l μ : ℝ) ∂D.m = v489123 η := by
  rw [D.w288990 (le_trans (by norm_num) h.w868376)]
  exact h.w172837.1
theorem w642391 {l : ℝ} (h : w478944 p η l) {j : ℕ} (hj : j ≤ n) :
    w530770 (w901719 D n (w108402 η l j) E) (w851296 W E) = j * v489123 η := by
  rw [← w918709 (D := D) hE, w335412 (D := D) hE hj fun _ => w735187]
  simp [w172837 h]
theorem w762931 {l : ℝ} (h : w478944 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    w530770 (w901719 D n (w108402 η l j) E) (w901719 D n (w108402 η l j') E) = j * v489123 η := by
  rw [w335412 (D := D) hE (hj.trans hj') fun i => w902644 l j' i,
    Finset.sum_eq_card_nsmul (b := v489123 η) fun i hi => ?_]
  · simp
  simp only [w108402, if_pos ((Finset.mem_range.1 hi).trans_le hj), w386194, w172837 h]
theorem w328966 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    w530770 (w901719 D n (w108402 η l j) E) (w647302 D n η Λ E) = 0 := by
  rw [w273397, w335412 (D := D) hE hj fun _ => w077428]
  simp [w343855 hl]
theorem w049391 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    w530770 (w901719 D n (w108402 η l j) E) (w901719 D n (w108402 η l' j') E) = 0 := by
  rw [w335412 (D := D) hE hj fun i => w902644 l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold w108402
  split_ifs <;> simp [w859693 hd hl hl' e]
theorem w490694 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') :
    w381257 Finset.univ (fun l : Λ => w901719 D n (w108402 η l n) E) ⊞₂ w647302 D n η Λ E = w851296 W E := by
  rw [w218713 (D := D) hE _ fun q : Λ => w902644 (η := η) q n, w273397,
    ← (w625531 (D := D) ?_ (fun _ => w077428) 0 hE).1, ← w918709 (D := D) hE]
  · refine w057658 (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, w108402, if_pos hi, Finset.sum_coe_sort Λ (w609296 η)]
    exact w804273 hd
  · exact fun i => by rw [Finset.sum_apply]; exact w093637 fun q _ => w902644 _ _ _
end w357961.w534253.w357961.w080701.w695525
