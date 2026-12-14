import P.M04593
import P.M44677

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w501935 : w942697 := by
  intro ad w944720 w654577 w613781 L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ w156263 hA ψ hψ
  have w222759 := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (w156263.2 ▸ hA) w156263.1
  have key : ψ = (-1 : ℝ) • fun β : w267866 L t => w553964 (w907786 Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← v885827.v596929 hon he, ← w156263.2, finrank_span_eq_card w156263.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ v359387.v509008 w156263 i)
    have := hB.char
    have hu : w691979 β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [w650715, this]
    obtain ⟨-, p2, w042049⟩ := w613781 Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨w042049, w182631⟩ := w042049 (w691979 β.1)
    have h1 : w085440 (w691979 β.1) (w479701 Q e) (wt (w691979 β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((w654577.w316019 Ω _ r' (w691979 β.1) _ _ (w251884 _) fun j => (w042049 j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← w182631 (w251884 _) hu a, w650715, w944720 L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [v861911.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((w654577.w581994 Ω _ r' (w479701 Q e)).2 (w691979 β.1) (wt (w691979 β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := w042049 j
      rw [hc]
      exact (w691979 β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).w267048 _ r' e _ hon]
    simp [w553964, w650715]
  rw [key, w222759.w327158.smul _ _ d1, ← d2, w156263.2]
  exact ⟨w222759.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end w439130.w893729.v999155
