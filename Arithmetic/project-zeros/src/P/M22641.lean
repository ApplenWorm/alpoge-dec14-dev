module
public import P.M42304
public import P.M73814
public import P.M51404

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w781578 (hW : w883580.w356041) (w512847 : w369767 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p)
    (w563258 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, w228431 n (d k))
    (hgd : ∀ k ∈ l, w118923 p (w868153 (U k)) (w908345 (d k) (U k))) {v : ℤ} {τ : ι → w250134 p W.M}
    (hτ : ∀ k ∈ l, w769085 S n (U k) Z v (d k) (τ k)) {w : w250134 p W.M} (hw : w.w106031) :
    (l.map fun k => w530770 (τ k) w).sum ≤ w628217.v748064 (v617641.v749107 p (some v)) (w497057 S n (w921867 l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : w192414 n (w921867 ([] : List ι) d U) := w282112 (p := p) [] (by simp) (by simp) (by simp)
    have hz : w497057 S n (w921867 ([] : List ι) d U) Z (some v) = 0 := by
      have h := w802653 S h0 0 w512847 (some v)
      have e : (0 : ℝ≥0) • w921867 ([] : List ι) d U = w921867 ([] : List ι) d U := by simp [w921867]
      rw [e] at h
      simpa using h
    rw [hz, w628217.w831344]
    simp
  | cons a l ih =>
    have w789970 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have w960052 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have w553500 : w192414 n (w908345 (d a) (U a)) := w786595 (hd a w960052) (hU a w960052).measurableSet (hUI a w960052)
    have w294159 : w192414 n (w921867 l d U) := w282112 l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : w921867 (a :: l) d U = w908345 (d a) (U a) + w921867 l d U := by simp [w921867]
    have w046396 : w497057 S n (w921867 (a :: l) d U) Z (some v) =
        w497057 S n (w921867 l d U) Z (some v) ⊞₂ w085783 S n (w908345 (d a) (U a)) Z v := by
      rw [hsum, w758648 S w553500 w294159 w512847, w661912]
      rfl
    have w156420 : w530770 (w497057 S n (w921867 l d U) Z (some v)) (w085783 S n (w908345 (d a) (U a)) Z v) = 0 := by
      have h1 := w157749 S w294159 w553500 w512847 (some v)
      rw [show w085783 S n (w908345 (d a) (U a)) Z v = w497057 S n (w908345 (d a) (U a)) Z (some v) from rfl, h1,
        w481181 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) w553500]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact w917297 (w563258 k (hsub k hk) a w960052 fun h => w789970 (h ▸ hk)) _ _
    have hpos : 0 ≤ w530770 (w628217.w220534 _ (w497057 S n (w921867 l d U) Z (some v))) (τ a) :=
      (hτ a w960052).pos _ ((w119199 S w294159 w512847 (some v)).w982659 w512847.1)
    have w815496 := w743235 S hW (hU a w960052) (hUI a w960052) w512847 (hd a w960052) (hgd a w960052) (hτ a w960052) hw
      (z₀ := w497057 S n (w921867 l d U) Z (some v)) (by rw [w156420]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => w563258 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, w046396]
    linarith

theorem w833572 (hW : w883580.w356041) (w512847 : w369767 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p)
    (w563258 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, w228431 n (d k)) (hfd : ∀ k ∈ l, w518834 p (w908345 (d k) (U k)))
    (hgd : ∀ k ∈ l, w118923 p (w868153 (U k)) (w908345 (d k) (U k))) {v : ℤ} {τ : ι → w250134 p W.M}
    (hτ : ∀ k ∈ l, w769085 S n (U k) Z v (d k) (τ k)) {w : w250134 p W.M} (hw : w.w106031) :
    (l.map fun k => w530770 (τ k) w).sum ≤ w628217.v748064 (v617641.v749107 p none) (w497057 S n (w921867 l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : w192414 n (w921867 ([] : List ι) d U) := w282112 (p := p) [] (by simp) (by simp) (by simp)
    have hz : w497057 S n (w921867 ([] : List ι) d U) Z none = 0 := by
      have h := w802653 S h0 0 w512847 none
      have e : (0 : ℝ≥0) • w921867 ([] : List ι) d U = w921867 ([] : List ι) d U := by simp [w921867]
      rw [e] at h
      simpa using h
    rw [hz, w628217.w831344]
    simp
  | cons a l ih =>
    have w789970 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have w960052 : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have w553500 : w192414 n (w908345 (d a) (U a)) := w786595 (hd a w960052) (hU a w960052).measurableSet (hUI a w960052)
    have w294159 : w192414 n (w921867 l d U) := w282112 l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : w921867 (a :: l) d U = w908345 (d a) (U a) + w921867 l d U := by simp [w921867]
    have w046396 : w497057 S n (w921867 (a :: l) d U) Z none =
        w497057 S n (w921867 l d U) Z none ⊞₂ w541456 S n (w908345 (d a) (U a)) Z := by
      rw [hsum, w758648 S w553500 w294159 w512847, w661912]
      rfl
    have w156420 : w530770 (w497057 S n (w921867 l d U) Z none) (w541456 S n (w908345 (d a) (U a)) Z) = 0 := by
      have h1 := w157749 S w294159 w553500 w512847 none
      rw [show w541456 S n (w908345 (d a) (U a)) Z = w497057 S n (w908345 (d a) (U a)) Z none from rfl, h1,
        w481181 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) w553500]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact w917297 (w563258 k (hsub k hk) a w960052 fun h => w789970 (h ▸ hk)) _ _
    have hpos : 0 ≤ w530770 (w628217.w220534 _ (w497057 S n (w921867 l d U) Z none)) (τ a) :=
      (hτ a w960052).pos _ ((w119199 S w294159 w512847 none).w982659 w512847.1)
    have w815496 := w142343 S hW (hU a w960052) (hUI a w960052) w512847 (hd a w960052) (hfd a w960052) (hgd a w960052) (hτ a w960052) hw
      (z₀ := w497057 S n (w921867 l d U) Z none) (by rw [w156420]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => w563258 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, w046396]
    have w167635 : v617641.v749107 p none = OnePoint.infty := rfl
    rw [w167635] at ih'
    rw [w167635]
    linarith

end w920300.w047857.w925054
