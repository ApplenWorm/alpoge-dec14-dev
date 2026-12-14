module
public import P.M30483
public import P.M63448
public import P.M01095
public import P.M08107

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w003011.w738663
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w682150 {K : Type} [Field K] {W : w058570 K} {ι Γ : Type} (Z : w131897 → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, v050344 Z (u i)) : v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (w140289 (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (w140289 (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem w207658 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, w849085 n (a i))
    {E : ι → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 (fun o i => E i o)) :
    w225675 (w381257 s fun i => w.v886128.v439092 P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.v376252 P n (a i) (a i) := by
  have hcone : (fun i => w.v886128.v439092 P n (a i) (E i)) =
      fun i => (w.v886128.core P).v133105 (w255659 (w.v886128.sys P h7) n (a i) (E i)) := by
    funext i
    unfold w883580.w178017.v439092
    rw [dif_pos h7]
  rw [hcone, ← Core.w544622 (w.v886128.core P) s fun i => w255659 (w.v886128.sys P h7) n (a i) (E i), ((w.v886128.core P).w870966 _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.v376252 P n (a i) (a i)]
  unfold w381257
  have hl : ∀ i ∈ s.toList, w849085 n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, w909958]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.v886128.sys P h7).w152097 (w369767.v122109 hE i)).2 _
      (Cone.w616143 (w.v886128.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      w369767.w589678 hE fun t h => hi (h ▸ t.2)
    have hfix := w682150 (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => w255659 (w.v886128.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.v886128.sys P h7).w152097 (w369767.v122109 hE j)).2 _
          (Cone.w616143 (w.v886128.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [w145035 hind hN.1 hN.2 hfix, ← w206583,
      Cone.w789026 (w.v886128.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (w369767.v122109 hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end w883580.Field.v690086.w003011.w738663
