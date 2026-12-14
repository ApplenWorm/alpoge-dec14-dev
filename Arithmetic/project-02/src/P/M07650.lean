import P.M26994
import P.M85140
import P.M40265
import P.M59196

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

open w467604 in
theorem w988241 : w066810 := by
  intro w265480 K nm cn wr w109143 L Ω F _ _ _ _ _ _ t ht hg C n hn r e li he
  have m := w265480.w246212.mean L Ω t ht
  have le : ∀ f : F, w181039 fun b : w267866 L t => ∀ w, w549286 b.1 w C.X.x → w f ≤ 1 := fun f =>
    (eq_or_ne f 0).elim (fun h => ⟨1, one_ne_zero, by simp [h]⟩) fun h =>
      mono (w109143 L Ω F t ht hg C f h) fun b hb w hw => (hb w hw).le
  have inv := Matrix.nonsing_inv_mul _ (wr Ω F C.X r e li).isUnit
  generalize (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))⁻¹ = A at inv
  refine mono (m.both _ _ (nm L Ω F t ht hg C).2.2 (m.both _ _ (all m Finset.univ _ fun j _ => le (e j))
    (all m Finset.univ _ fun x : Fin r × Fin r => fun _ => le (A x.1 x.2)))) fun b ⟨⟨S, M, hM, hG⟩, h1, h2⟩ a => ?_
  have := S.pos
  rw [v861911.ν, (cn L Ω F t ht C.X b S M hM.pre n hn _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (he j))).2, 
    ← Finset.sup_const (Finset.univ_nonempty (α := S.ι)) (Finset.univ.sup fun j => b.1 (a j))]
  refine Finset.sup_congr rfl fun i _ => ?_
  have w806244 := (K.w672110 L Ω F t ht C.X b).1
  have d1 : ∀ f, M.v i (C.X.D f) ≤ M.v i f := by simpa [C.X.hD] using (w806244 _ _ (hG i)).2
  obtain ⟨z0, d2⟩ := w806244 _ _ (K.vertex L Ω F t ht C.X b S M hM.pre i).2.1
  have d3 : M.v i (C.X.D (M.z i)) = 1 := ((d1 _).trans (hM.frame i).1).antisymm (by
    simpa [C.X.hD, (hG i).w995748, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero (M.v i)).2 z0))] using d2 C.X.x)
  rw [w289150.w393737, map_div₀, map_zpow₀, d3, one_zpow, div_one]
  refine le_antisymm ((M.v i).map_sum_le fun j hj => ?_) (Finset.sup_le fun j _ => ?_)
  · rw [(hG i).w567911]
    exact (mul_le_of_le_one_right' (h1 j hj _ (hG i))).trans (Finset.le_sup (f := fun j => b.1 (a j)) hj)
  · have w485701 : ∀ l : ℕ, M.v i (∑ j, C.X.D^[l] (e j) * algebraMap Ω F (a j)) ≤ M.v i (∑ j, a j • e j) := fun l => by
      induction l with
      | zero => simp [Algebra.smul_def, mul_comm]
      | succ l ih => simpa [Function.iterate_succ_apply', mul_comm, -Function.iterate_succ] using (d1 _).trans ih
    have e1 := congrFun (Matrix.mulVec_mulVec (fun j => algebraMap Ω F (a j)) A
      (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))) j
    rw [inv, Matrix.one_mulVec] at e1
    rw [← hM.ext i, ← e1, Matrix.mulVec, dotProduct]
    refine (M.v i).map_sum_le fun l _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (h2 (j, l) (Finset.mem_univ _) _ (hG i))).trans (w485701 l)

end w439130.w902588.w880667
