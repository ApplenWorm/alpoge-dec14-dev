module
public import P.M47972
public import P.M68071
public import P.M67268
public import P.M74183
public import P.M12605
public import P.M69302
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable {K : Type} [Field K] (W : w058570 K)

theorem w545772 {Γ : Type} [Fintype Γ] {Z Z' : w131897 → Γ} (h : Loc Z) (h' : Loc Z') {τ T : ℝ}
    (hτ : v780494 (fun ω => Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : Real.log (Fintype.card Γ) ≤ T) :
    dist (w851296 W Z) (w851296 W Z') ≤ 2 * w176568 τ T := by
  set w855738 := v780494 (fun ω => Z ω ≠ Z' ω) with hpe
  have w643374 : 0 ≤ w855738 := by simp only [hpe, v780494]; exact MeasureTheory.measureReal_nonneg
  have w551961 : 0 ≤ τ := w643374.trans hτ
  have hcard : ∀ Y : w131897 → Γ, (Set.range Y).ncard ≤ Fintype.card Γ := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have h1 := w956931 h h' (hcard Z)
  have h2 := w956931 h' h (hcard Z')
  have hsym : v780494 (fun ω => Z' ω ≠ Z ω) = w855738 := by simp only [hpe, ne_comm]
  have w286148 : H (v908891 Z' Z) = H (v908891 Z Z') := by
    apply le_antisymm
    · exact w899499 (h.v908891 h') fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact w899499 (h'.v908891 h) fun ω ω' e => by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have w427748 : Real.binEntropy w855738 ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨w643374, by linarith⟩ ⟨w551961, by linarith⟩ hτ
  have w463900 : w855738 * Real.log (Fintype.card Γ) ≤ τ * T :=
    mul_le_mul hτ hT (Real.log_natCast_nonneg _) w551961
  have hA : H (v908891 Z Z') - H Z' ≤ Real.binEntropy τ + τ * T := by linarith
  have hB : H (v908891 Z Z') - H Z ≤ Real.binEntropy τ + τ * T := by
    rw [← w286148]; rw [hsym] at h2; linarith
  calc dist (w851296 W Z) (w851296 W Z') ≤ √(H (v908891 Z Z') - H Z') + √(H (v908891 Z Z') - H Z) := w626059 h h'
    _ ≤ w176568 τ T + w176568 τ T := add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    _ = 2 * w176568 τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type}

theorem w024786 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • w381257 s u = w381257 s fun i => c • u i := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w903466.w658576, ih]

theorem w531503 [DecidableEq σ] (s : Finset σ) (u : σ → X) {j : σ} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : w381257 s u = u j := by
  unfold w381257
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      List.foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij => hz i (List.mem_cons_of_mem a hi) hij
      simp only [List.map_cons, List.foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, w903466.w305512]
        simp [List.mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij => h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

theorem w419839 {𝒦 : Set X} (h : w062227 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    List.foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

theorem w298875 {𝒦 : Set X} (h : w062227 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    w381257 s u ∈ 𝒦 :=
  w419839 h _ hu

theorem w135078 {𝒦 : Set X} (h : w062227 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.v084743 ha hA (h.box _ hb _ hB), ← h.v084743 hA hb hB, w661912 A b, h.v084743 hb hA hB,
    ← h.v084743 ha hb (h.box _ hA _ hB)]

theorem w201865 {𝒦 : Set X} (h : w062227 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (w573381 : ∀ i, v i ∈ 𝒦) : w381257 s u ⊞₂ w381257 s v = w381257 s fun i => u i ⊞₂ v i := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, w135078 h (hu a) (w419839 h l hu) (w573381 a) (w419839 h l w573381)]

theorem w862793 {𝒦 : Set X} (h : w062227 𝒦) {z : X} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : w530770 z (w381257 s u) = ∑ i ∈ s, w530770 z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [h.add _ (hu a) _ (w419839 h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j}

omit [Fintype ι] in
theorem w932272 {I : ι → Finset v642603} (w578199 : ∀ j, DependsOn (Z j) (I j : Set v642603))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    w851296 W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => w851296 W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← w246748 (W := W) ()]
    exact w715882 (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set v642603) := by
      intro x y hxy
      funext j
      exact w578199 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (w878789 (W := W) (w188743 (w578199 a) hdl hdis)).1]
    apply w715882
    · intro ω ω' e
      simp only [v908891, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

theorem w729136 {I : ι → Finset v642603} (w578199 : ∀ j, DependsOn (Z j) (I j : Set v642603))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) :
    w851296 W (fun ω j => Z j ω) = w381257 Finset.univ fun j => w851296 W (Z j) := by
  unfold w381257
  rw [← w932272 W w578199 hd _ (Finset.nodup_toList _)]
  apply w715882
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, Finset.mem_toList.2 (Finset.mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

theorem w291336 (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

theorem w974486 (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) {j k : ι} (hjk : j ≠ k) :
    w530770 (w851296 W (Z j)) (w851296 W (Z k)) = 0 := by
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  rw [← w446982 g, w700113 g (hL j), w700113 g (hL k)]
  exact (w878789 (w188743 (w578199 j) (w578199 k) (hd hjk))).2

private theorem w544622 (c : Core W) {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.v133105 (w381257 s u) = w381257 s fun i => c.v133105 (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    exact c.w272226
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, c.w046540, ih]

theorem w124370 (c : Core W) (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : c.v133105 (w392675 c.W' Z t) = w392675 W Z t := by
  unfold w392675
  rw [w544622]
  congr 1
  funext j
  rw [c.w460046, c.w740514 (hL j)]

theorem w177003 (c : Core W) (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, w062227 𝒦 ∧ ∀ j, w851296 c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := c.W') w512847 (x := fun j => w851296 c.W' (Z j))
    fun j => ⟨w386961 (hL j), w866599 (hL j)⟩
  exact ⟨𝒦, w209780, hmem⟩

theorem w634177 {𝒦 : Set W.M.F} (w209780 : w062227 𝒦) (hmem : ∀ j, w851296 W (Z j) ∈ 𝒦) {z : W.M.F} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : w530770 z (w392675 W Z s) = ∑ j, (s j : ℝ) * w530770 z (w851296 W (Z j)) := by
  unfold w392675
  rw [w862793 w209780 hz _ fun i => w209780.smul _ _ (hmem i)]
  simp only [w903466.w659468]

theorem w568908 (c : ℝ≥0) (t : ι → ℝ≥0) : w392675 W Z (c • t) = c • w392675 W Z t := by
  simp only [w392675, w024786, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem w801805 [DecidableEq ι] (j : ι) (c : ℝ≥0) : w392675 W Z (Pi.single j c) = c • w851296 W (Z j) := by
  unfold w392675
  rw [w531503 _ _ (Finset.mem_univ j) fun i _ hij => by simp [Pi.single_apply, hij]]
  simp

theorem w794198 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    w392675 W Z (t + t') = w392675 W Z t ⊞₂ w392675 W Z t' := by
  obtain ⟨c⟩ := w483252 hK W
  obtain ⟨𝒦, w209780, hmem⟩ := w177003 W c w512847 hL
  rw [← w124370 W c hL, ← w124370 W c hL, ← w124370 W c hL, ← c.w046540]
  congr 1
  unfold w392675
  rw [w201865 w209780 _ (fun i => w209780.smul _ _ (hmem i)) fun i => w209780.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, w903466.w224828]

theorem w366109 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    w530770 (w392675 W Z t) (w392675 W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := w483252 hK W
  obtain ⟨𝒦, w209780, hmem⟩ := w177003 W c w512847 hL
  rw [← w124370 W c hL, ← w124370 W c hL, (c.w870966 _ _).1]
  have hm : w392675 c.W' Z t ∈ 𝒦 := w298875 w209780 _ fun i => w209780.smul _ _ (hmem i)
  rw [w634177 c.W' w209780 hmem hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w903466.w044525, w634177 c.W' w209780 hmem (hmem k), Finset.sum_eq_single k]
  · rw [w903466.w206583, w761826 (hL k)]
    ring
  · intro j _ hjk
    rw [w974486 c.W' w512847 hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem w231015 (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) : w392675 W Z 1 = w851296 W (fun ω j => Z j ω) := by
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  apply MulAction.injective g
  simp only [w392675, w093033, Pi.one_apply, one_smul]
  rw [w700113 g (w291336 hL)]
  have h1 : (fun j => g • w851296 W (Z j)) = fun j => w851296 W (w205776 g (Z j)) := funext fun j => w700113 g (hL j)
  rw [h1]
  exact (w729136 W (Z := fun j => w205776 g (Z j)) w578199 hd).symm

end w883580
