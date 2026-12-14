module

public import P.M62551

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w368836
open w903466 v767560

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem w734597 (h : w062227 𝒦) : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by simp [w381257]
theorem w660159 (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  rw [w381257, w381257, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem w024786 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • w381257 s u = w381257 s fun i => c • u i := by
  rw [w381257, w381257]
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons a l ih => exact (w658576 c _ _).trans (congrArg _ ih)

theorem w703333 (h : w062227 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.v084743 hx hy (h.box _ hz _ hw), ← h.v084743 hy hz hw, w661912 y z, h.v084743 hz hy hw,
    ← h.v084743 hx hz (h.box _ hy _ hw)]

theorem w761187 (h : w062227 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (w573381 : ∀ i ∈ s, v i ∈ 𝒦) :
    (w381257 s fun i => u i ⊞₂ v i) = w381257 s u ⊞₂ w381257 s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => w573381 i (Finset.mem_insert_of_mem hi)
    rw [w665105 h ha fun i hi => h.box _ (hu i hi) _ (w573381 i hi), w665105 h ha hu, w665105 h ha w573381,
      ih hu' hv', w703333 h (hu a (by simp)) (w573381 a (by simp)) ((w734597 h).w381257 hu') ((w734597 h).w381257 hv')]

theorem w975095 (h : w062227 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (w381257 s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [w665105 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← w224828, one_smul]

theorem w862793 (h : w062227 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w530770 z (w381257 s u) = ∑ i ∈ s, w530770 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [w665105 h ha hu, h.add _ (hu a (by simp)) _ ((w734597 h).w381257 hu') _ hz, ih hu', Finset.sum_insert ha]

theorem w200271 (h : w062227 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    w381257 (t.map f) u = w381257 t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, w665105 h (by simpa using ha) (by simpa using hu), w665105 h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem w447227 (h : w062227 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    w381257 (Finset.range (n + 1)) u = w381257 (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, w665105 h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    w661912]
theorem w179350 (h : w062227 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    w381257 (Finset.range (n + 1)) u = u 0 ⊞₂ w381257 (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', w665105 h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    w200271 h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem w593050 (h : w062227 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    w381257 (Finset.range n) u = w381257 Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, w200271 h _ fun i _ => hu _ i.2]
  rfl
theorem w060105 (h : w062227 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : w381257 (Finset.range n) u = w381257 (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [w447227 h mem, h0 n hj n.lt_succ_self, w360789, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem w488738 {n n' : X} (h : n ⊞₂ n' = 0) : w848504 {z | w478944 n n' z} :=
  ⟨w858241 n n', fun c _ hx => w478944.smul hx c, fun _ hx _ hy => w478944.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
theorem w666157 {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (w224517 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, w478944 (n i) (n' i) (n l) ∧ w478944 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, w521195 (n i) ∧ w748083 (n i)) (hn' : ∀ i ∈ s, w521195 (n' i) ∧ w748083 (n' i)) :
    w381257 s n ⊞₂ w381257 s n' = 0 ∧ w521195 (w381257 s n) ∧ w521195 (w381257 s n') ∧
      ∀ z, (∀ i ∈ s, w478944 (n i) (n' i) z) → w478944 (w381257 s n) (w381257 s n') z := by
  simp only [← Finset.mem_toList] at w224517 comm hn hn' ⊢
  unfold w381257
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, w478944 (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        w478944 (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ w521195 ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      w521195 ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, w478944 (n i) (n' i) z) →
        w478944 ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨w858241 _ _, w858241 _ _⟩, w360789 _, fun q _ => (w468558 q).le,
      fun q _ => (w468558 q).le, fun z _ => by simp [w478944]⟩
  | cons a l ih =>
    obtain ⟨w403448, w066619, w252960, w350471, w990904⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := w710409 (w224517 a ha) w066619 (w403448 a ha).1 (w403448 a ha).2
    have shift := fun {x : W.M.F} (hx : w521195 x) (k : w478944 (n a) (n' a) x) =>
      w524001 (w224517 a ha) (hn a ha) (hn' a ha) hx ((w560912.w880964.w584887 (w224517 a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨w478944.box (w224517 i hi) (comm i hi a ha).1 (w403448 i hi).1,
      w478944.box (w224517 i hi) (comm i hi a ha).2 (w403448 i hi).2⟩, ?_⟩
    rw [w661912 (n a), w661912 (n' a)]
    exact ⟨sum, (shift w252960 (w403448 a ha).1).1, (shift w350471 (w403448 a ha).2).2, fun z hz => both z (hz a ha) (w990904 z hz)⟩

variable {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ}
omit [W.IsDense] in
theorem w019281 : w521195 (0 : W.M.F) := fun q _ => (w468558 q).le
theorem w627729 (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) (hu : v050344 Z' u) :
    w530770 (x ⊞₂ y) u = w530770 y u := by
  simpa using (w986775 h hN w019281 (by simpa using hN) hx (w140289 Z).1.zero hy hu).2.1
theorem w375557 (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) (hy' : v050344 Z' y')
    (a b : ℝ≥0) : w530770 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * w225675 x ^ 2 + w530770 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (w986775 h (hN.smul a) (hN.smul b) (w224828 a b x ▸ hN.smul _) ((w140289 Z).1.smul a _ hx)
    ((w140289 Z).1.smul b _ hx) hy hy').2
  rwa [w335579, w206583, w224828] at this
theorem w433596 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : w521195 F) (hF : v050344 Z F) (w943557 : v050344 Z' Ξ) (hx : v050344 Z' x)
    (hy : v050344 Z' y) (c : ℝ≥0) (hn : w623087 Ξ x y) : w623087 (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (w140289 (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, v050344 Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [w658576, ← mul_smul, ← (w375557 h hN hF hz (cone.smul t _ w943557) 1 (t * c)).2, one_smul]
  rw [w623087, w831518, ← hn, w831518]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (w408906 h (hN.smul _) ((w140289 Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ w943557))
    (cone.box _ hy _ (cone.smul t _ w943557))).1

end w357961.w080701.w368836
