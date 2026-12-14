module

public import P.M13559

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.w541013.w928397.w032843
open w357961 w357961.w080701 w903466 v767560

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X}

theorem v275147 (h : w062227 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.v084743 hx hy hz, w661912 x y, h.v084743 hy hx hz]

theorem w821314 (h : w062227 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (w821314 h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem w092999 (h : w062227 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y _ =>
    intro hl
    simp only [List.foldr_cons]
    exact v275147 h (hl y (by simp)) (hl x (by simp)) (w821314 h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem w298875 {σ : Type} (h : w062227 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w381257 s u ∈ 𝒦 := by
  unfold w381257
  refine w821314 h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem w665105 {σ : Type} [DecidableEq σ] (h : w062227 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : w381257 (insert a s) u = u a ⊞₂ w381257 s u := by
  unfold w381257
  rw [w092999 h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def v957874 {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := w381257 Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem w568194 (h : w062227 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : v957874 b c ∈ 𝒦 :=
  w298875 h fun α _ => h.smul _ _ (hb α)

theorem w411955 (h : w062227 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    v957874 b c ⊞₂ v957874 b c' = v957874 b (c + c') := by
  unfold v957874
  rw [← w368836.w761187 h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact w368836.w660159 fun α _ => by rw [w224828]; rfl

theorem w855624 (a : ℝ≥0) (c : ι → ℝ≥0) : a • v957874 b c = v957874 b (a • c) := by
  unfold v957874
  rw [w368836.w024786]
  exact w368836.w660159 fun α _ => by rw [smul_smul]; rfl

theorem w325211 (h : w062227 𝒦) : v957874 b (0 : ι → ℝ≥0) = 0 := by
  unfold v957874
  rw [w368836.w660159 (v := fun _ => (0 : X)) fun α _ => by simp,
    w368836.w975095 h h.zero, w903466.v171606]

theorem w540612 {σ : Type} [DecidableEq σ] (h : w062227 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : w381257 s (fun j => v957874 b (c j)) = v957874 b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [w368836.w715694, Finset.sum_empty, w325211 h]
  | insert a s ha ih =>
    rw [w665105 h ha fun i _ => w568194 h hb _, ih, w411955 h hb, Finset.sum_insert ha]

theorem w965969 [DecidableEq ι] (h : w062227 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : v957874 b (Pi.single α 1) = b α := by
  unfold v957874
  rw [← Finset.insert_erase (Finset.mem_univ α),
    w665105 h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    w368836.w660159 (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), w903466.v720974],
    w368836.w975095 h h.zero, w903466.v171606, w360789, Pi.single_eq_same, one_smul]

theorem w953085 (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : w062227 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    w381257 (Finset.range n) (fun j => a j • w381257 (Finset.range (j + 1)) d) =
      w381257 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, w381257 (Finset.range m) d ∈ 𝒦 := fun m => w298875 h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [w368836.w447227 h (fun i _ => h.smul _ _ (hD _)), ih,
      w368836.w447227 h (fun i _ => h.smul _ _ (hd i))]
    have e1 : w381257 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        w381257 (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          w381257 (Finset.range n) (fun i => a n • d i) := by
      rw [← w368836.w761187 h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine w368836.w660159 fun i hi => ?_
      rw [w224828, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • w381257 (Finset.range (n + 1)) d = w381257 (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [w368836.w447227 h (fun i _ => hd i), w658576, w368836.w024786]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.v084743 (w298875 h fun i _ => h.smul _ _ (hd i)) (w298875 h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem w668390 {σ : Type} [DecidableEq σ] (h : w062227 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : w381257 s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [w368836.w715694, Finset.sum_empty, w903466.v720974]
  | insert b s hb ih =>
    rw [w665105 h hb fun i _ => h.smul _ _ hy, ih, w224828, Finset.sum_insert hb]

theorem w152671 (h : w062227 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (w381257 (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((w381257 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      w381257 (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (w381257 (Finset.range (j + 1)) d ⊞₂ (w381257 (Finset.range r) e ⊞₂ c)) := by
  have hE : w381257 (Finset.range r) e ∈ 𝒦 := w298875 h fun i _ => he i
  have hY : w381257 (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, w381257 (Finset.range m) d ∈ 𝒦 := fun m => w298875 h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have w316332 : (w381257 (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (w381257 (Finset.range (j + 1)) d ⊞₂ (w381257 (Finset.range r) e ⊞₂ c))) =
      (w381257 (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (w381257 (Finset.range r) e ⊞₂ c) := by
    rw [w368836.w660159 (v := fun j => (σ j - σ (j + 1)).toNNReal • w381257 (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (w381257 (Finset.range r) e ⊞₂ c)) fun j _ => w658576 _ _ _,
      w368836.w761187 h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      w668390 h hY, Finset.range_eq_Ico, w953085 σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact w368836.w660159 fun i hi =>
      by rw [w953085 σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [w316332, w658576, w368836.w024786]
  rw [w368836.w660159 (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => w658576 _ _ _,
    w368836.w761187 h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have w239445 : (w381257 (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (w381257 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      w381257 (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← w368836.w761187 h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine w368836.w660159 fun j _ => ?_
    rw [w224828, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (w381257 (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := w298875 h fun j _ => h.smul _ _ (hd j)
  have hB : (w381257 (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := w298875 h fun j _ => h.smul _ _ (he j)
  have hC : (w381257 (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    w298875 h fun j _ => h.smul _ _ (he j)
  rw [h.v084743 hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.v084743 hB hC (h.smul _ _ hc), w239445]

end w920300.w541013.w928397.w032843

end
