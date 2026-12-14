module

public import P.M89986
public import P.M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w695525
open w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w108402 (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then w609296 η l else 0
def w157507 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, w609296 η l

theorem w766684 : w485894 p 0 := w485894.const 0
theorem w735187 : w485894 p 1 := w485894.const 1
theorem w093637 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, w485894 p (γ i)) :
    w485894 p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => w485894.add) w766684 h
theorem w902644 (l : ℝ) (j i : ℕ) : w485894 p (w108402 η l j i) := by
  unfold w108402
  split_ifs
  exacts [w856684 η l, w766684]
theorem w077428 : w485894 p (w157507 η Λ) :=
  w735187.v121055 (w093637 (p := p) fun l _ => w856684 η l).1

theorem w386194 (l μ : ℝ) : w609296 η l μ * w609296 η l μ = w609296 η l μ := by
  by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
theorem w343855 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : w609296 η l μ * w157507 η Λ μ = 0 := by
  by_cases hμ : μ ∈ w247121 η l
  · have : w609296 η l μ ≤ ∑ l ∈ Λ, w609296 η l μ :=
      Finset.single_le_sum (f := (w609296 η · μ)) (fun _ _ => zero_le) hl
    rw [w609296, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [w157507, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [w609296, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l')
include hd
theorem w258770 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ w247121 η l) (hμ' : μ ∈ w247121 η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem w859693 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : w609296 η l μ * w609296 η l' μ = 0 := by
  by_cases hμ : μ ∈ w247121 η l
  · rw [w609296, w609296, Set.indicator_of_notMem fun hμ' => e (w258770 hd hl hl' hμ hμ'), mul_zero]
  · rw [w609296, Set.indicator_of_notMem hμ, zero_mul]
theorem w804273 : ∑ l ∈ Λ, w609296 η l + w157507 η Λ = 1 := by
  funext μ
  rw [w157507, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ w247121 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (w609296 η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (w258770 hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (w609296 η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem w775807 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) : w369767 fun ω (q : σ × Fin n) => w117678 p q.2 (E q.1 ω) :=
  hE.comp (w546029 ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (w510632 (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def w604208 (E : w131897 → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, w485894 p (γ i)) ∧ y = w901719 D n γ E}

theorem w273397 : w647302 D n η Λ = w901719 D n fun _ => w157507 η Λ := rfl
theorem w057658 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : w131897 → ZMod (p ^ n)) :
    w901719 D n γ E = w901719 D n γ' E := w660159 fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
include hE
theorem w158565 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, w485894 p (γ i)) (c : ℝ≥0) :
    w901719 D n (c • γ) E = c • w901719 D n γ E := (w625531 h h c hE).2.1
theorem w217297 : w901719 D n 0 E = 0 := by
  simpa using w158565 (D := D) hE (γ := 0) (fun _ => w766684) 0

theorem w770315 : w062227 (w604208 D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => w117678 p i ∘ E)
    (hE.comp (w546029 (Equiv.ofBijective _ (w510632 (p := p) n))))
  refine flat.w703836 ⟨⟨0, fun _ => w766684, (w217297 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (w158565 hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (w625531 hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.w298875 fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem w218713 {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, w485894 p (γ q i)) :
    w381257 s (fun q => w901719 D n (γ q) E) = w901719 D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [w715694, Finset.sum_empty, w217297 hE]
  | insert a s ha ih =>
    rw [w665105 (w770315 hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (w625531 (h a) (fun i => Finset.sum_apply i s γ ▸ w093637 fun q _ => h q i) 1 hE).1]

theorem w335412 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) :
    w530770 (w901719 D n (w108402 η l j) E) (w901719 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((w609296 η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(w625531 (w902644 l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [w108402, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [w108402, Finset.mem_range.1 hi]

omit hE in
theorem w172837 {l : ℝ} (h : w478944 p η l) : ∫ μ, (w609296 η l μ : ℝ) ∂D.m = v489123 η := by
  rw [D.w288990 (le_trans (by norm_num) h.w868376), h.w172837.1]

theorem w642391 {l : ℝ} (h : w478944 p η l) {j : ℕ} (hj : j ≤ n) :
    w530770 (w901719 D n (w108402 η l j) E) (w851296 W E) = j * v489123 η := by
  rw [← w918709 (D := D) hE, w335412 hE hj fun _ => w735187]
  simp [w172837 h]
theorem w762931 {l : ℝ} (h : w478944 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    w530770 (w901719 D n (w108402 η l j) E) (w901719 D n (w108402 η l j') E) = j * v489123 η := by
  rw [w335412 hE (hj.trans hj') (w902644 l j'), Finset.sum_congr rfl fun i hi => by
    rw [w108402, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [w386194, w172837 h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem w328966 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    w530770 (w901719 D n (w108402 η l j) E) (w647302 D n η Λ E) = 0 := by
  rw [w273397, w335412 hE hj fun _ => w077428]
  simp [w343855 hl]
theorem w049391 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    w530770 (w901719 D n (w108402 η l j) E) (w901719 D n (w108402 η l' j') E) = 0 := by
  rw [w335412 hE hj (w902644 l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold w108402
  split_ifs <;> simp [w859693 hd hl hl' e]

theorem w490694 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') :
    w381257 Finset.univ (fun l : Λ => w901719 D n (w108402 η l n) E) ⊞₂ w647302 D n η Λ E = w851296 W E := by
  rw [w218713 hE _ fun (l : Λ) => w902644 l n, w273397, ← (w625531 (fun i => Finset.sum_apply i _
    (fun l : Λ => w108402 η l n) ▸ w093637 fun l _ => w902644 l n i) (fun _ => w077428) 1 hE).1,
    ← w918709 (D := D) hE]
  refine w057658 (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← w804273 hd, ← Finset.sum_coe_sort Λ]
  simp only [w108402, ite_eq_left hi]

end w357961.w080701.w695525
