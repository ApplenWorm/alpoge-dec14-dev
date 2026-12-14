module
public import P.M24467
public import P.M24057
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w774468

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def v892529 {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def w223211 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : w889322 w Γ := w062687 c (v892529 f) v665726

def v113546 (t : ℕ → w889322 w Γ) : ℕ → w889322 w Γ
  | 0 => v665726
  | n + 1 => add (v113546 t n) (t n)

private theorem w633388 {Θ : Type} (f : Γ → Θ) (a b : Γ) : v892529 f a = v892529 f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ v892529 f b := by
      rw [← h]
      simp [v892529]
    simpa [v892529] using ha
  · intro h
    ext x
    simp [v892529, h]

private theorem w262857 {Θ w223361 : Type} (Z : w131897 → Θ) (Z' : w131897 → w223361)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : w851296 w.A.tow058570 Z = w851296 w.A.tow058570 Z' :=
  w715882 (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem w124987 {𝒦 : Set w.A.M.F} (w209780 : w062227 𝒦) (t : ℕ → w889322 w Γ) (X : w131897 → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (v113546 t n).Y X = w381257 (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, w715694]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, w665105 w209780 (by simp) hmem]
    show (v113546 t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, w661912]

theorem w885705 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : w131897 → Γ) :
    (w223211 (w := w) c f).Y X = c • w851296 w.A.tow058570 (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • w851296 w.A.tow058570 (fun o => v892529 f (X o)) = _
  rw [w305512, w262857 (fun o => v892529 f (X o)) (fun o => f (X o)) (fun ω ω' => w633388 f _ _)]

theorem w544287 {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → w889322 w Γ} {y : ℕ → w889322 w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (v113546 t n) (v113546 y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact v637389 (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section w662055

variable {Γ Φ : Type} [Fintype Γ]

private def w495640 {m : ℕ} (v : v617641) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then v070966 v (fun l => x (p.1, l)) p.2 else 0

private theorem w469157 {m : ℕ} (v : v617641) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    w495640 v i x = w495640 v i y ↔ w694338 v i x = w694338 v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [w495640, p.2.2, w694338] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [w495640, hp, w694338] using h'
    · simp [w495640, hp]

private theorem w147116 {m : ℕ} (v : v617641) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : w495640 v j x = w495640 v j y) : w495640 v i x = w495640 v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [w495640, hp, hp.trans hij] using h'
  · simp [w495640, hp]

omit [Fintype Γ] in
private theorem w105788 {m : ℕ} (v : v617641) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) :
    w851296 w.A.tow058570 (fun o => w495640 v i (T (X o))) =
      w851296 w.A.tow058570 (fun o => w694338 v i (T (X o))) :=
  w262857 _ _ fun _ _ => w469157 v i _ _

theorem w654650 (m : ℕ) (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    w623087 (v211162 (w := w) m v T) (v113546 (fun i => w223211 1 fun a => w694338 v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, w209780, hmem⟩ := w920300.v173046.w798822.w017083 (w := w) X hX (fun i a => w495640 v i (T a))
    (fun i j hij a b h => w147116 v hij h)
  have hF : ∀ i, w851296 w.A.tow058570 (fun o => w694338 v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← w105788]
    exact hmem i
  have h1 : (v211162 (w := w) m v T).Y X =
      w381257 (Finset.range m) fun i => w851296 w.A.tow058570 (fun o => w694338 v i (T (X o))) := rfl
  rw [h1, w124987 w209780 _ X _ m fun i _ => ⟨by simp only [w885705, one_smul], hF i⟩]
  exact (dist_self _).le

theorem w585374 {k m : ℕ} (w815056 : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    w623087 (w062687 ((m - k : ℕ) : ℝ≥0) id (v211162 (w := w) k (some s) T))
      (v113546 (fun i => if i < k then w223211 1 (fun a => w694338 (some s) i (T a)) else w223211 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, w209780, hmem⟩ := w920300.v173046.w798822.w017083 (w := w) X hX
    (fun i a => if i < k then (Sum.inl (w495640 (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact w147116 _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, w851296 w.A.tow058570 (fun o => w694338 (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [w262857 (fun o => (Sum.inl (w495640 (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => w694338 (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (w469157 _ _ _ _))] at h'
  have w018610 : w851296 w.A.tow058570 X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [w262857 (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => w851296 w.A.tow058570 (fun o => w694338 (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else w851296 w.A.tow058570 X with hu
  have w284447 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact w018610
  have h1 : (w062687 ((m - k : ℕ) : ℝ≥0) id (v211162 (w := w) k (some s) T)).Y X =
      w381257 (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • w851296 w.A.tow058570 X := rfl
  have h2 := w124987 w209780 (fun i => if i < k then w223211 1 (fun a => w694338 (some s) i (T a))
      else w223211 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, w885705, one_smul]
        · simp only [hu, hi, ite_false, w885705, one_smul]
          rfl, w284447 i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : w381257 (Finset.range k) u = w381257 (Finset.range k) p := w660159 fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : w381257 (Finset.Ico k m) u = w381257 (Finset.Ico k m) fun _ => w851296 w.A.tow058570 X :=
    w660159 fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, w062227.w300962 w209780 hdisj fun i _ => w284447 i, e1, e2, w975095, Nat.card_Ico]
  exact (dist_self _).le

theorem w312318 {k m : ℕ} (w815056 : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    w623087 (w062687 0 id (v211162 (w := w) k none T))
      (v113546 (fun i => if i + k < m then v665726 else w223211 1 fun a => w694338 none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, w209780, hmem⟩ := w920300.v173046.w798822.w017083 (w := w) X hX (fun i a => w495640 none i (T a))
    (fun i j hij a b h => w147116 none hij h)
  set p : ℕ → w.A.M.F := fun i => w851296 w.A.tow058570 (fun o => w694338 none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← w105788]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have w284447 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact w062227.zero w209780
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (w062687 0 id (v211162 (w := w) k none T)).Y X =
      w381257 (Finset.range k) p ⊞₂ (0 : ℝ≥0) • w851296 w.A.tow058570 X := rfl
  have h2 := w124987 w209780 (fun i => if i + k < m then v665726 else w223211 1 fun a => w694338 none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, w885705, one_smul], w284447 i⟩
  rw [h1, h2, w903466.v720974, w360789]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le w815056
  have h3 : w381257 (Finset.range (k + d)) u = w381257 (Finset.range k) p := by
    refine w062227.w159539 w209780 (fun i _ => w284447 i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, w087532], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end w662055

end w920300.v193216.w774468
