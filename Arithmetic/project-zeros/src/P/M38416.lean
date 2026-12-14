module
public import P.M42304
public import P.M73814
public import P.M42674
public import P.M26364

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

def w473946 {α : Type} (l : List α) (u : α → w250134 p W.M) : w250134 p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem w322068 {α : Type} (a : α) (l : List α) (u : α → w250134 p W.M) :
    w473946 (a :: l) u = u a ⊞₂ w473946 l u := rfl

private theorem w403005 (s : OnePoint (w702044 p)) : (0 : w250134 p W.M).v892529 s = 0 := by
  simpa using w628217.w407761 (0 : w250134 p W.M) s 0

private theorem w319857 : (0 : w250134 p W.M).w106031 ∧ (0 : w250134 p W.M).v201174 = 0 := by
  have h := w628217.w366098 (ξ := (0 : w250134 p W.M)) (a := 0)
  simp only [w903466.v720974, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [w628217.w106031, h], by simp [w628217.v201174, h]⟩

private theorem w021460 (w512847 : w369767 Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → w250134 p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ v383305 p) (w563258 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, w228431 n (c k)) (w906234 : ∀ k ∈ l, w948984 p (w908345 (c k) (U k)))
    (hT : ∀ k ∈ l, w769085 S n (U k) Z 0 (c k) (T k)) :
    (w473946 l T).w106031 ∧ (w473946 l T).v201174 ≤ (l.map fun k => (T k).v201174).sum ∧
      (∀ g : w328301, w205776 g Z = Z → w628217.hom (W.act.hom g) (W.w610832 g Unit) (w473946 l T) = w473946 l T) ∧
      (∀ v : v617641, (w473946 l T).v892529 (v617641.v749107 p v) = w497057 S n (w921867 l c U) Z v) ∧
      ∀ ξ : w250134 p W.M, (l.map fun k => w530770 ξ (T k)).sum ≤ w530770 ξ (w473946 l T) := by
  induction l with
  | nil =>
    obtain ⟨w194738, h0d⟩ := w319857 (p := p) (W := W)
    refine ⟨w194738, by simp [w473946, h0d], fun g _ => w560912.w200962 _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [w947854 S w512847 [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact w403005 _
    · simp [w473946]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have w032132 : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨w679092, w102495, w809140, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => w563258 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => w906234 k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have w553500 := hT a ha
    rw [w322068]
    refine ⟨w553500.w361703.box w679092, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ w473946 l T).v593690 ≤ (T a).v593690 + (w473946 l T).v593690 := w628217.w590836 _ _
      have h1 : (T a ⊞₂ w473946 l T).v201174 ≤ (T a).v201174 + (w473946 l T).v201174 := by
        unfold w628217.v201174
        rw [← ENNReal.toReal_add w553500.w361703 w679092]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨w553500.w361703, w679092⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have w495259 : ∀ y : W.M.F, w322504.w842033 (W.act.hom g) (W.w610832 g Unit) y = g • y := fun y => rfl
      rw [w883580.w747117.w151272, w809140 g hg]
      congr 1
      exact w628217.w028829 _ _ fun t => by rw [w628217.w884748, w495259]; exact w553500.fix t g hg
    · intro v
      have w022392 : w183652 p n (w908345 (c a) (U a)) (w921867 l c U) = 0 := by
        rw [w953755 l (fun k hk => hc k (hsub k hk)) (fun k hk => w032132 k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (w786595 (hc a ha) (w032132 a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact w917297 (w563258 a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have w201631 : 0 ≤ w530770 (T a) (w473946 l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact w550278 w512847.1 w553500.fix (hT k (hsub k hk)).pos
      have w741467 := w553500.w899386 (w906234 a ha) v
      have w500537 : w530770 ((T a).v892529 (v617641.v749107 p v)) ((w473946 l T).v892529 (v617641.v749107 p v)) ≤ w530770 (T a) (w473946 l T) := by
        rw [w741467, ihn v, w157749 S (w786595 (hc a ha) (w032132 a ha) (hUI a ha))
          (w282112 l (fun k hk => hc k (hsub k hk)) (fun k hk => w032132 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) w512847 v, w022392]
        exact w201631
      have hR : w497057 S n (w921867 (a :: l) c U) Z v =
          w497057 S n (w908345 (c a) (U a)) Z v ⊞₂ w497057 S n (w921867 l c U) Z v := by
        simp only [w947854 S w512847 (a :: l) hc w032132 hUI v,
          w947854 S w512847 l (fun k hk => hc k (hsub k hk)) (fun k hk => w032132 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [w628217.w649441 _ _ _ w500537, w741467, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := w903466.w828581 ξ (T a) (w473946 l T)
      linarith

theorem w170238 (w512847 : w369767 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ v383305 p)
    (w563258 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, w228431 n (c k))
    (w906234 : ∀ k ∈ l, w948984 p (w908345 (c k) (U k))) {T : ι → w250134 p W.M}
    (hT : ∀ k ∈ l, w769085 S n (U k) Z 0 (c k) (T k)) :
    (w473946 l T).w106031 ∧ (w473946 l T).v201174 ≤ (l.map fun k => (T k).v201174).sum ∧
      (∀ s, v050344 Z ((w473946 l T).v892529 s)) ∧
      (∀ v : v617641, (w473946 l T).v892529 (v617641.v749107 p v) = w497057 S n (w921867 l c U) Z v) ∧
      ∀ ξ : w250134 p W.M, (l.map fun k => w530770 ξ (T k)).sum ≤ w530770 ξ (w473946 l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := w021460 S w512847 l hl hU hUI w563258 hc w906234 hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (w473946 l T).v892529 s = w322504.w842033 (W.act.hom g) (W.w610832 g Unit) ((w473946 l T).v892529 s) := rfl
    _ = (w628217.hom (W.act.hom g) (W.w610832 g Unit) (w473946 l T)).v892529 s := (w628217.w884748 _ _ _ _).symm
    _ = (w473946 l T).v892529 s := by rw [hh g hg]

end w920300.w047857.w925054
