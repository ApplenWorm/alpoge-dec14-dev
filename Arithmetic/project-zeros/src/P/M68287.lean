module
public import P.M19487
public import P.M56884
public import P.M74170
public import P.M85189
public import P.M52063
public import P.M68884
public import P.M85237
public import P.M05742
public import P.M47207
public import P.M01722

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

def w494603 (L : w325693 p n) (B : Set ℝ) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (s : v617641) (u : ℕ → v617641) :
    W.M.F :=
  w497057 S n (w186447 r L.a L.b L.c) Z s ⊞₂
    (w381257 (w884317 L.a L.lo) fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) ⊞₂
    w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s

namespace w733989

theorem w079558 (z : W.M.F) (l : List W.M.F) :
    (l.map (w530770 z)).sum ≤ w530770 z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := w828581 z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem w178441 {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, w530770 z (u i) ≤ w530770 z (w381257 s u) := by
  have h := w079558 z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem w305934 {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ w304091 G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, w360789]
      exact w304091.pt hx
    · exact w304091.box (w304091.pt hx) h

theorem w512465 {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : w381257 s u = 0 ∨ w304091 G (w381257 s u) := by
  refine w305934 (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem w646176 {I J : Set ℝ} (hIJ : I ⊆ J) {t : w228079 r} (ht : w038208 I t) : w038208 J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem w742282 (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => w861882 a B e := by
  intro e _ e' _ w713276
  show Disjoint (w861882 a B e) (w861882 a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have w860464 : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 w860464 with ⟨w984677, h1b⟩
  rcases abs_lt.1 h2' with ⟨w536068, h2b⟩
  rcases Nat.lt_or_gt_of_ne w713276 with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end w733989

theorem w690941 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {B : Set ℝ} (hB : w129042 L B)
    (s : v617641) :
    ∃ u : ℕ → v617641, ∀ Z : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 Z →
      dist (w474316 S L r N ℓ (fun _ => 0) Z s)
        (w494603 S L B Z s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ^ 2 ≤ w739605 p r n := by
  classical
  have w112154 := w599229.w303855 (r := r) L
  have w294159 := fun e => w599229.w561073 (r := r) L hB.1 e
  have w236722 := w599229.w368586 (r := r) L hB.1
  have w925635 : ∀ e : ℕ, ∃ v : v617641, Odd e → ∀ Z : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 Z →
      w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z v) ^ 2 ≤
        w530770 (w474316 S L r N ℓ (fun _ => 0) Z s) (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, v050344 (fun _ : w131897 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => w834850 g
      obtain ⟨v, w573381⟩ := w455568 S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z w512847 => w573381 Z hfix w512847 (v724198.w873154 w512847.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using w925635
  refine ⟨u, fun Z w512847 => ?_⟩
  have hu : ∀ e : ℕ, Odd e → w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) ^ 2 ≤
      w530770 (w474316 S L r N ℓ (fun _ => 0) Z s) (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) :=
    fun e he => hu' e he Z w512847
  rw [w494603, w714229.w971349 N (s.v500975 p), w360789]
  have w916062 : MeasurableSet (w118222 (L.a : ℝ)) := by
    unfold w118222
    exact measurableSet_le measurable_const measurable_id
  have w285542 : ∀ e : ℕ, MeasurableSet (w861882 (L.a : ℝ) B e) := fun e =>
    (hB.1.diff w916062).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have w040816 : MeasurableSet (w058728 (L.a : ℝ) L.lo B) :=
    (w916062.union (Finset.measurableSet_biUnion _ fun e _ => w285542 e)).compl
  have w018621 : w038208 (w118222 (L.a : ℝ)) (w186447 r L.a L.b L.c) := by
    intro i j μ hμ
    simp [w186447, Set.indicator, hμ]
  have w522187 : ∀ e, w038208 (w861882 (L.a : ℝ) B e) (w130026 r L.a L.c L.w675108 B e) := by
    intro e i j μ hμ
    simp [w130026, Set.indicator, hμ]
  have w446205 : w038208 (w058728 (L.a : ℝ) L.lo B) (w552469 r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [w552469, Set.indicator, hμ]
  have w053378 : ∀ e, w861882 (L.a : ℝ) B e ⊆ (w118222 (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have w289520 : w118222 (L.a : ℝ) ⊆ (w058728 (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have w594343 : ∀ e ∈ w884317 (L.a : ℝ) L.lo, w861882 (L.a : ℝ) B e ⊆ (w058728 (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : w228079 r}, w192414 n t → ∀ v : v617641, w225675 (w497057 S n t Z v) ^ 2 = w183652 p n t t := by
    intro t ht v
    rw [← w206583]
    exact w157749 S ht ht w512847 v
  have hnorm := w599229.w238013 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : w131897 => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => w834850 g) w512847 (v724198.w873154 w512847.1) hB s
  have h0 : w225675 (v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ^ 2 = 0 := by
    rw [w714229.w971349 N (s.v500975 p), w986523]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq w112154 s, ← hsq w236722 s,
    Finset.sum_congr rfl fun e _ => (hsq (w294159 e) (u e)).symm] at hnorm
  have w079149 := w599229.w768896 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : w131897 => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => w834850 g) w512847 (v724198.w873154 w512847.1) s
  have w328233 := w599229.w766180 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : w131897 => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => w834850 g) w512847 (v724198.w873154 w512847.1) hB s
  set h := w474316 S L r N ℓ (fun _ => 0) Z s with hh
  set A := w497057 S n (w186447 r L.a L.b L.c) Z s with hA
  set X := w381257 (w884317 L.a L.lo) fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e) with hX
  set C := w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s with hC
  have w244328 : X = 0 ∨ w304091 (w943132 S n Z (w118222 (L.a : ℝ))ᶜ) X :=
    w733989.w512465 _ _ fun e _ =>
      ⟨_, u e, w294159 e, w733989.w646176 (w053378 e) (w522187 e), rfl⟩
  have w611673 : w530770 A X ≤ 0 := by
    rcases w244328 with h0 | hw
    · rw [h0, w087532]
    · exact w643557 S hW hn w512847 w916062 w112154 w018621 s hw
  have w503518 : w304091 (w943132 S n Z (w058728 (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have w074282 : A ∈ w943132 S n Z (w058728 (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, w112154, w733989.w646176 w289520 w018621, rfl⟩
    rcases w733989.w512465 (G := w943132 S n Z (w058728 (L.a : ℝ) L.lo B)ᶜ)
        (w884317 L.a L.lo) (fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e))
        (fun e he => ⟨_, u e, w294159 e, w733989.w646176 (w594343 e he) (w522187 e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, w360789]
      exact w304091.pt w074282
    · exact w304091.box (w304091.pt w074282) hw
  have w377750 : w530770 (A ⊞₂ X) C ≤ 0 := by
    rw [w044525]
    exact w643557 S hW hn w512847 w040816 w236722 w446205 s w503518
  have w876650 : w225675 X ^ 2 = ∑ e ∈ w884317 L.a L.lo, w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) ^ 2 :=
    w930320 S hW hn w512847 (w884317 L.a L.lo) (fun e => w861882 (L.a : ℝ) B e) w285542
      (w733989.w742282 _ _ _) (fun e => w130026 r L.a L.c L.w675108 B e) w294159 w522187 u
  have w536135 : w225675 (A ⊞₂ X ⊞₂ C) ^ 2 ≤ w225675 A ^ 2 +
      ∑ e ∈ w884317 L.a L.lo, w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) ^ 2 + w225675 C ^ 2 := by
    rw [w909958 (A ⊞₂ X) C, w909958 A X, w876650]
    linarith
  have w443869 : ∑ e ∈ w884317 L.a L.lo, w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) ^ 2 ≤ w530770 h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact w733989.w178441 h _ _
  have w022291 : w530770 h A + w530770 h X + w530770 h C ≤ w530770 h (A ⊞₂ X ⊞₂ C) := by
    have h1 := w828581 h (A ⊞₂ X) C
    have h2 := w828581 h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = w225675 x ^ 2 + w225675 x' ^ 2 - 2 * w530770 x x' := by
    intro x x'
    unfold w530770
    ring
  rw [hd]
  linarith

end w920300.w651662
