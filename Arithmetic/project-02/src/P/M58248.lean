import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w366586 : w398987 := by
  intro hC hP hI hG hA hO hK L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have w794211 := hP L Ω b hb
  obtain ⟨i₀⟩ := S.pos
  have g : ∀ i, w549286 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => ((k.w290733 i f).1 (g i)).1
  obtain ⟨d, e, hs, on⟩ := hO L Ω F b hb f S.ι V.v i₀ (hC.w438562 Ω F f ((hI L Ω F b hb _ f).2 (g i₀)).2.2.1).1 hf
  have nm : ∀ p : Fin d → Polynomial Ω, w223440 V.v (∑ j, aeval f (p j) * e j) = Finset.univ.sup fun j => w902116 b (p j) :=
    fun p => by
      have := on fun j => aeval (AdjoinSimple.gen Ω f) (p j)
      simpa only [Algebra.smul_def, Valuation.comap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen,
        (gp i₀).1] using this
  have le : ∀ (p : Fin d → Polynomial Ω) j, w902116 b (p j) ≤ w223440 V.v (∑ j, aeval f (p j) * e j) := fun p j =>
    nm p ▸ Finset.le_sup (f := fun j => w902116 b (p j)) (Finset.mem_univ j)
  have e1 : ∀ i j, V.v i (e j) ≤ 1 := fun i j => by
    have := on (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    refine (w123788 _ _ i).trans (this.trans_le (Finset.sup_le fun l _ => ?_))
    split_ifs <;> simp
  have co : ∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), w902116 b q = 1 ∧
      ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, w902116 b (p k j) ≤ w223440 V.v (a k) := fun J _ a => by
    choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := a k)))
    obtain ⟨p, q, w087246, h⟩ := (gp i₀).2.2 (J × Fin d) fun x => r x.1 x.2
    refine ⟨fun k j => p (k, j), q, w087246, fun k => ⟨?_, fun j => ?_⟩⟩
    · rw [← hr k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← (h (k, j)).2, Algebra.smul_def, ← mul_assoc, mul_comm (aeval f q)]; rfl
    · rw [← hr k, on, ← (h (k, j)).1]
      exact Finset.le_sup (f := fun j => V.v i₀ (r k j)) (Finset.mem_univ j)
  have w293067 : ∀ (p : Fin d → Polynomial Ω) (p' : Fin d → Polynomial L), (∀ j, w781595 b (p j) (p' j)) → ∀ i,
      V.red i (∑ j, aeval f (p j) * e j) = ∑ j, aeval (V.red i f) (p' j) * V.red i (e j) ∧
        V.v i (∑ j, aeval f (p j) * e j) ≤ 1 := fun p p' h i => by
    have h1 : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => ((gp i).1 _).trans_le (w794211.size _ _ (h j)).1
    have := hV.w503447 Finset.univ _ fun j _ => hV.w585049 (h1 j) (e1 i j)
    exact ⟨this.1.trans (Finset.sum_congr rfl fun j _ => by
      rw [hV.w574632 _ _ _ (h1 j) (e1 i j), k.poly i f _ _ (f1 i) (h j)]), this.2⟩
  refine ⟨d, e, e1, fun p h => funext fun j => (w794211.zero _).1 ?_, co, fun p h => funext fun j => ?_, fun u => ?_⟩
  · exact nonpos_iff_eq_zero.1 ((le p j).trans (w246239.2 fun i => by simp [h]))
  · have := w293067 _ p fun j => w794211.lift (p j)
    exact (w794211.size _ _ (w794211.lift (p j))).2.2 ((le (fun j => (p j).map (algebraMap L Ω)) j).trans_lt
      ((w922063 zero_lt_one).2 fun i => (hV.w156057 _ _ (this i).2).1 ((this i).1.trans (h i))))
  · choose c c1 c2 using fun i => hV.w429765 i (u i)
    obtain ⟨a, ha⟩ := hA L Ω F b hb S.ι V.v hV.inj k.w321506 c 1 zero_lt_one
    have a1 : ∀ i, V.v i a ≤ 1 := fun i => by simpa using hV.w924352 (ha i).le (c1 i)
    obtain ⟨p, q, w087246, h⟩ := co Unit fun _ => a
    choose p' hp using fun j => w794211.red _ (((h ()).2 j).trans (w246239.2 a1))
    obtain ⟨q', hq⟩ := w794211.red q w087246.le
    refine ⟨p', q', fun h0 => ((w794211.size _ _ hq).2.1 h0).ne w087246, fun i => ?_⟩
    rw [← (w293067 _ p' hp i).1, ← (h ()).1, hV.w574632 _ _ _ (((gp i).1 q).trans w087246).le (a1 i), k.poly i f _ _ (f1 i) hq,
      (hV.w511416 (a1 i) (c1 i)).2 (ha i), c2]

end w439130.w902588.w984841
