module

public import P.M62551

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w368836
open w903466 v767560
section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem w734597 (h : w062227 𝒦) : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by simp [w381257]
theorem w660159 (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  rw [w381257, w381257, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem w024786 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • w381257 s u = w381257 s fun i => c • u i := by
  simp only [w381257]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [w658576, ih]
theorem w703333 (h : w062227 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.v084743 (h.box _ hx _ hy) hz hw, h.v084743 hx hy hz, w661912 y z, ← h.v084743 hx hz hy,
    h.v084743 (h.box _ hx _ hz) hy hw]
theorem w761187 (h : w062227 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (w573381 : ∀ i ∈ s, v i ∈ 𝒦) :
    (w381257 s fun i => u i ⊞₂ v i) = w381257 s u ⊞₂ w381257 s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨w026888, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, w356495⟩ := (Finset.forall_mem_insert _ _ _).1 w573381
    rw [w665105 h ha fun i hi => h.box _ (hu i hi) _ (w573381 i hi), w665105 h ha hu,
      w665105 h ha w573381, ih us w356495, w703333 h w026888 va ((w734597 h).w381257 us) ((w734597 h).w381257 w356495)]
theorem w975095 (h : w062227 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (w381257 s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [w665105 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← w224828, one_smul]
theorem w862793 (h : w062227 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w530770 z (w381257 s u) = ∑ i ∈ s, w530770 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨w026888, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [w665105 h ha hu, h.add _ w026888 _ ((w734597 h).w381257 us) _ hz, ih us, Finset.sum_insert ha]
theorem w200271 (h : w062227 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : w381257 (t.map f) u = w381257 t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨w026888, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, w665105 h (by simpa using ha), w665105 h ha hu, ih us]
    simpa using ⟨w026888, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem w447227 (h : w062227 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    w381257 (Finset.range (n + 1)) u = w381257 (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [w665105 h Finset.notMem_range_self hu', w661912]
theorem w179350 (h : w062227 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    w381257 (Finset.range (n + 1)) u = u 0 ⊞₂ w381257 (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [w665105 h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (w200271 h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem w593050 (h : w062227 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    w381257 (Finset.range n) u = w381257 Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact w200271 h _ fun i _ => hu i i.isLt
theorem w060105 (h : w062227 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : w381257 (Finset.range n) u = w381257 (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [w447227 h hK, h0 m hjm (by omega), w360789, ih fun i hi hi' => h0 i hi (by omega)]
theorem w488738 {n n' : X} (h : n ⊞₂ n' = 0) : w848504 {z | w478944 n n' z} :=
  ⟨w858241 n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
omit [W.IsDense] in
theorem w019281 : w521195 (0 : W.M.F) := fun p _ => (w468558 p).le
theorem w666157 {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (w224517 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, w478944 (n i) (n' i) (n l) ∧ w478944 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, w521195 (n i) ∧ w748083 (n i)) (hn' : ∀ i ∈ s, w521195 (n' i) ∧ w748083 (n' i)) :
    w381257 s n ⊞₂ w381257 s n' = 0 ∧ w521195 (w381257 s n) ∧ w521195 (w381257 s n') ∧
      ∀ z, (∀ i ∈ s, w478944 (n i) (n' i) z) → w478944 (w381257 s n) (w381257 s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ w521195 x ∧ w521195 x' ∧ (∀ b ∈ s, w478944 (n b) (n' b) x ∧ w478944 (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, w478944 (n i) (n' i) z) → w478944 x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨w360789 0, w019281, w019281, fun _ _ => ⟨w858241 _ _, w858241 _ _⟩,
      fun z _ => by simp [w478944]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, w337609⟩ := w710409 (w224517 a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : w521195 x) (k : w478944 (n a) (n' a) x) =>
      w524001 (w224517 a ha) (hn a ha) (hn' a ha) hx ((w560912.w880964.w083920 (w224517 a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, w661912 (n a), w661912 (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (w224517 b hb) (comm b hb a ha).1,
        (hp b hb).2.box (w224517 b hb) (comm b hb a ha).2⟩, fun z hz' => w337609 z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ}
theorem w627729 (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y)
    (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u := by
  have := (w986775 h hN w019281 (by rwa [w360789]) hx (w140289 Z).1.zero hy hu).2.1
  rwa [w305512, w087532, zero_add] at this
theorem w375557 (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y)
    (hy' : v050344 Z' y') (a b : ℝ≥0) : w530770 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * w225675 x ^ 2 + w530770 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := w986775 h (hN.smul a) (hN.smul b) (by rw [w224828]; exact hN.smul _)
    ((w140289 Z).1.smul a x hx) ((w140289 Z).1.smul b x hx) hy hy'
  rw [w335579, w206583, w224828] at this
  exact this.2
theorem w433596 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : w521195 F) (hF : v050344 Z F) (w943557 : v050344 Z' Ξ)
    (hx : v050344 Z' x) (hy : v050344 Z' y) (c : ℝ≥0) (hn : w623087 Ξ x y) :
    w623087 (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (w140289 Z').1.smul t Ξ w943557
  have key : ∀ (t : ℝ≥0) {w}, v050344 Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [w658576, smul_smul, ← (w375557 h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold w623087 w831518 at hn ⊢
  simp only [key _ hx, key _ hy, (w408906 h (hN.smul _) ((w140289 Z).1.smul _ F hF)
    ((w140289 Z').1.box _ hx _ (ht _)) ((w140289 Z').1.box _ hy _ (ht _))).1]
  exact hn
end w357961.w080701.w368836
