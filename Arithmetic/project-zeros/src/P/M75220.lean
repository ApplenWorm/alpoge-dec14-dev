module

public import P.M97387
public import P.M19620
public import P.M27479
public import P.M41576
public import P.M62551
public import P.M65838
public import P.M71103

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w052195
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def v122270 (h : Ext L) (K : Finset v642603) : Set h.W.M.F := {x | w521195 x ∧ w964890 K x}

def w809109 (h : Ext L) (K : Finset v642603) : Set h.W.M.F := {x | w964890 K x}

theorem w419486 (K : Finset v642603) : w848504 (v122270 h K) where
  zero := ⟨fun p _ => (w903466.w468558 p).le, (w070183 K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (w070183 K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.w038301 h).2.1 x y hx.1 hy.1, (w070183 K).1.box x hx.2 y hy.2⟩

theorem w910708 (K : Finset v642603) : w848504 (w809109 h K) := (w070183 K).1

theorem w638203 {K K' : Finset v642603} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ v122270 h K) : x ∈ v122270 h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem w706410 {K K' : Finset v642603} (hd : Disjoint K K') : ∀ x ∈ v122270 h K, ∀ y ∈ w809109 h K', w530770 x y = 0 := by
  haveI := h.w175832
  intro x hx y hy
  exact w450247 hd hx.1 hx.2 hy

theorem v227210 {K K' : Finset v642603} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ v122270 h K)
    (hx' : x' ∈ v122270 h K) (hy : y ∈ w809109 h K') (hy' : y' ∈ w809109 h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  w243425 (w419486 K) (w910708 K') (w706410 hd) hx hx' hy hy'

theorem w161857 (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [w661912, w360789]

theorem w960837 (g : w328301) (x : h.W.M.F) : w225675 (g • x) = w225675 x := by
  unfold w225675
  conv_lhs => rw [← w834850 (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure w153885 (h : Ext L) (I' : Finset v642603) (y : h.W.M.F) where
  σ : ℕ → w328301
  J : ℕ → Finset v642603
  w119464 : ∀ j, w964890 (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  w821279 : Pairwise fun j j' => Disjoint (J j) (J j')
  w876644 : ∀ j, ∃ K : Finset v642603, Renaming (σ j).1 K ∧ Disjoint I' K

theorem w945056 {I I' : Finset v642603} (hd : Disjoint I I') {y : h.W.M.F} (hy : w964890 I y) :
    Nonempty (w153885 h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := w235487 (I := I') (I₁ := I) hd.symm ∅
  have w513829 : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.w215328 j)
  refine ⟨⟨σ, J, fun j => ?_, w513829, hc.w821279, fun j => ⟨I ∪ J j, (w617952.renaming (hc.w800454 j)).1, ?_⟩⟩⟩
  · have := w964890.w800454 (I := ∅) (by rwa [Finset.empty_union]) (hc.w800454 j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.w306285, (w513829 j).symm⟩

namespace w153885
variable {I' : Finset v642603} {y : h.W.M.F} (F : w153885 h I' y)

theorem v062926 {X : Type} [MulAction w328301 X] {x : X} (hx : w964890 I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.w876644 j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset v642603 := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := w080701.w502595 F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem w549911 : F.P 0 = 0 := rfl

theorem w990826 (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem w766289 (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem w517969 (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [w766289]; exact Finset.subset_union_right

theorem w871724 (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [w766289]; exact Finset.subset_union_left

theorem w229906 (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem w616286 (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.w821279 (Finset.mem_range.1 hj).ne

theorem w507255 (n : ℕ) : w225675 (F.c n) = w225675 y := w960837 _ _

theorem w333174 (n : ℕ) : F.c n ∈ w809109 h (F.J n) := F.w119464 n

variable (w328037 : w521195 y)
include w328037

theorem w320738 (n : ℕ) : F.c n ∈ v122270 h (F.J n) := ⟨w328037.g (F.σ n), F.w119464 n⟩

theorem w616143 (n : ℕ) : F.P n ∈ v122270 h (F.K n) := by
  induction n with
  | zero => exact (w419486 _).zero
  | succ n ih =>
    rw [w990826]
    exact (w419486 _).box _ (w638203 (F.w517969 n) ih) _ (w638203 (F.w871724 n) (F.w320738 w328037 n))

theorem w933941 (n : ℕ) : w225675 (F.P n) ^ 2 = n * w225675 y ^ 2 := by
  induction n with
  | zero => simp [w549911, w225675]
  | succ n ih =>
    have := (v227210 (F.w616286 n) (F.w616143 w328037 n) (F.w616143 w328037 n) (F.w333174 n) (F.w333174 n)).2.1
    rw [← w206583, w990826]
    change w530770 (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, w206583, w206583, ih, F.w507255]
    push_cast; ring

variable {z : h.W.M.F} (hz : w964890 I' z)
include hz

theorem w526655 (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.w229906 (n + 1)
  have e := (v227210 hd (w638203 (F.w517969 n) (F.w616143 w328037 n)) (w638203 (F.w871724 n) (F.w320738 w328037 n))
    ((w910708 I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← w990826]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← w224828, one_smul]

theorem w089377 (n : ℕ) : w530770 (F.s z n) (F.a z n) = n * w225675 z ^ 2 := by
  have hd := F.w229906 (n + 1)
  have e := (v227210 hd (w638203 (F.w517969 n) (F.w616143 w328037 n)) (w638203 (F.w871724 n) (F.w320738 w328037 n))
    ((w910708 I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, w706410 (F.w616286 n) _ (F.w616143 w328037 n) _ (F.w333174 n), w126598, w206583]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.w229906 (n + 1)
  have e := (v227210 hd (w638203 (F.w871724 n) (F.w320738 w328037 n)) (w638203 (F.w517969 n) (F.w616143 w328037 n))
    (w910708 I').zero ((w910708 I').smul t z hz)).2.2
  rw [w360789, w161857] at e
  rw [e, w661912 (F.c n), w990826]

theorem w924347 (n : ℕ) (t : ℝ≥0) : w964890 (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (w070183 _).1.box _ ((F.w616143 w328037 n).2.mono Finset.subset_union_left) _
    (((w910708 I').smul t z hz).mono Finset.subset_union_right)

theorem w984346 (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * w225675 y ^ 2 := by
  have e := (v227210 (F.w229906 N) (F.w616143 w328037 N) (w419486 _).zero
    ((w910708 I').smul (N : ℝ≥0) z hz) ((w910708 I').smul (N : ℝ≥0) z hz)).1
  rw [w161857, dist_self] at e
  unfold s
  rw [e, ← F.w933941 w328037 N]
  simp [w225675]

omit w328037 in
theorem w085926 (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [w497732, F.v062926 hz]; rfl

omit w328037 hz in
theorem w091934 (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, w549911, w161857]
  simp

omit w328037 hz in
theorem w520954 {z : h.W.M.F} {r o : ℝ} (w163894 : w682062 h r o y) (w184270 : w682062 h r o z) {n : ℕ} (hn : 1 ≤ n) :
    w682062 h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := w163894
  obtain ⟨z₀, hz₀, w441784⟩ := w184270
  set Q : ℕ → h.W.M.F := w080701.w502595 fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, w032032 (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [w903466.v720974] at this
      simpa [hQ, w080701.w502595] using this
    | succ k ih =>
      have hk : w032032 (F.σ k • y₀) r := by
        rw [w058570.v050755]; exact w553956.w714998 h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have w308868 : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [w549911, hQ, w080701.w502595]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            w933315 _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have w143865 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [w903466.v039638]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := w933315 _ _ _ _
        _ ≤ n * o + n * o := by
            rw [w903466.v039638]
            have := w308868 n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end w153885

end w920300.w379801.w052195
