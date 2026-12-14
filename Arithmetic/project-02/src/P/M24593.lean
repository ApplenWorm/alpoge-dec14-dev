import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w827607 : w471843 := by
  intro cl hK _ hI hIn w513829 k F _ _ _ _ X a b i hg hi hS
  obtain ⟨hloc, w537204⟩ := hK k F X
  have hg' : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
  have mem : ∀ n f, f ∈ X.R n 0 ↔ ∀ P : w877358 k F, P.v494659 (-(n * X.K P)) f := fun n f => by
    simp [Frame.R, cl.w335429 k F]
  have mul : ∀ (P : w877358 k F) (m n l : ℤ) (U : Submodule k F) f s, l = m + n → P.v494659 m f → (∀ u ∈ U, P.v494659 n u) →
      s ∈ box U (X.R b 0) → f • s ∈ box (v807956 P l) (X.R b 0) := fun P m n l U f s hl hf hU hs =>
    w358816 (fun u hu => (hloc _ _ _).2 (hl ▸ P.w058150 cl.w633397 hf (hU u hu))) hs
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨s, hs, rfl⟩
    have := (hIn k F X i s hs.2).2 _ _ hs.1
    rwa [add_zero, add_zero, ← add_smul, ← add_smul, ← add_zero (_ • X.K)] at this
  choose t ht w038255 using fun P => w513829 k F X (b • X.K + 0) i P (by rwa [add_zero, w706039, cl.w350606])
  let I : w877358 k F → Submodule k (F ⊗[k] F) := fun P => box (v807956 P (-((a + 2) * X.K P))) (X.R b 0)
  have hwt : ∀ P, w • t P ∈ I P := fun P =>
    mul P _ _ _ _ w _ (by simp; ring) ((mem _ _).1 hw P) (fun u hu => (hloc _ _ _).1 hu) (ht P).1
  have top : ∀ (U : Submodule k F) (f : F), ∀ s ∈ box U (X.R b 0), f • s ∈ box ⊤ (X.R b 0) := fun U f s hs =>
    w358816 (fun _ _ => Submodule.mem_top) hs
  have step : ∀ P, ∀ r ∈ Submodule.span F (w744042 X a b (i + 1) : Set (F ⊗[k] F)),
      ∃ e ∈ box ⊤ (X.R b 0) ⊓ w684590 X.D (i + 1), r - e ∈ I P ∧ ∀ P' ≠ P, e ∈ I P' := by
    intro P r hr
    obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hr
    choose h h1 h2 using fun l => (w537204 ((2 : ℤ) • X.K)).2.2.2.2.2.2 (by rw [w706039, cl.w350606]; omega) P (f l)
    refine ⟨∑ l, h l • (g l).1, sum_mem fun l _ => ⟨top _ _ _ (g l).2.1, w119205 _ (g l).2.2⟩, ?_,
      fun P' hP' => sum_mem fun l _ => ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine sum_mem fun l _ => ?_
      rw [← sub_smul, ← neg_sub]
      exact mul P _ _ _ _ _ _ (by simp; ring) (P.w621548 cl.w633397 (h1 l)) (fun u hu => (mem _ _).1 hu P) (g l).2.1
    · exact mul P' _ _ _ _ _ _ (by simp; ring) (h2 l P' hP') (fun u hu => (mem _ _).1 hu P') (g l).2.1
  obtain ⟨P₀⟩ := (cl.w807625 k F).nonempty
  have fin : ∀ s ∈ box ⊤ (X.R b 0), {P | s ∉ I P}.Finite := fun s hs =>
    w866021 (p := fun s => {P | s ∉ I P}.Finite)
      (fun u _ q hq => ((w537204 ((a + 2) • X.K)).2.2.1 u).subset fun P hP h =>
        hP (w343672 ((hloc _ _ _).2 (by simpa using h)) hq))
      (fun s s' h h' => (h.union h').subset fun P hP => by
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        exact hP (add_mem hn.1 hn.2)) hs
  choose e he he1 w441559 using fun P => step P (w • t P₀ - w • t P) (hS _ ⟨sub_mem (top _ _ _ (ht _).1) (top _ _ _ (ht _).1),
    by
      rw [w527055]
      exact ⟨sub_mem (w119205 _ (ht _).2) (w119205 _ (ht _).2), by simp [w084661, w038255]⟩⟩)
  obtain ⟨B, hB⟩ : ∃ B : Finset (w877358 k F), ∀ P ∉ B, w • t P₀ ∈ I P :=
    ⟨(fin _ (top _ w _ (ht P₀).1)).toFinset, fun P hP => by simpa using hP⟩
  refine ⟨w • t P₀ - ∑ P ∈ B, e P, ⟨?_, sub_mem (w119205 _ (ht _).2)
    (sum_mem fun P _ => w454684 _ (Nat.le_succ i) (he P).2)⟩, ?_⟩
  · have := (hI k F F (X.R b 0)).1 _ (fun P => v807956 P (-((a + 2) * X.K P))) _
      (sub_mem (top _ w _ (ht P₀).1) (sum_mem (t := B) fun P _ => (he P).1)) fun P => by
        by_cases hP : P ∈ B
        · rw [← Finset.add_sum_erase _ _ hP]
          convert sub_mem (add_mem (he1 P) (hwt P))
            (sum_mem (t := B.erase P) fun P' h => w441559 P' P (Finset.ne_of_mem_erase h).symm) using 1
          abel
        · exact sub_mem (hB P hP) (sum_mem fun P' h => w441559 P' P fun e => hP (e ▸ h))
    exact w570544 (fun u hu => (mem _ _).2 fun P => (hloc _ _ _).1 ((Submodule.mem_iInf _).1 hu P)) le_rfl this
  · rw [map_sub, map_sum, w084661, w038255, mul_one,
      Finset.sum_eq_zero fun P _ => w069638.1 (he P).2 i (Nat.lt_succ_self i), sub_zero]

end w439130.w902588.v878938
