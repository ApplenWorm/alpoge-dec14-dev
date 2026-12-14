import P.M20782
import P.M19223

noncomputable section

open MvPolynomial IsLocalRing w341306

namespace w675311

theorem w549352 : w566127 → w183922 → w251941 → w741649 → w552837 → v876945 → Stab := by
  intro w537204 fl sf hu ht hj s N d
  obtain ⟨q₁, p₁, hu⟩ := hu s N d
  obtain ⟨q₂, p₂, ht⟩ := ht s N d
  refine ⟨q₁ * q₂, Nat.mul_pos p₁ p₂, ?_⟩
  intro n a b k _ F hq ha hd hF h0 hM
  let E := AlgebraicClosure k
  have w880555 : ((q₁ * q₂ : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero _).2 hq
  rw [Nat.cast_mul] at w880555
  have mm := (w537204.w547636 s N k F).2.2.2.2.2.1 E (algebraMap k E)
  have hF' : w294144 d (map (algebraMap k E) F) := mm.2.2.2.2 d hF
  have f1 : w279385 n d a b ⊤ F := ((fl s N n d a b k ⊤ F hF).1 h0).2 hM
  have f2 : w279385 n d a b ⊤ (map (algebraMap k E) F) :=
    ((fl s N n d a b k ⊤ F hF).2.2 f1).2.2 E ⊤ (by
      ext x
      simp [ValuationSubring.mem_comap])
  have hY : ∀ Y : Matrix (Fin N) (Fin N) E, w393319 Y (map (algebraMap k E) F) = 0 → Y = 0 := by
    intro Y hY
    obtain ⟨g, y, Z, w512847, rfl, h1, h2⟩ := hj s N d E _ Y hF' hY
    have hG : w294144 d (w547636 g.val (map (algebraMap k E) F)) := ((w537204.w547636 s N E _).2.2.2.1 d hF').1 g.val
    have w207706 := ((fl s N n d a b E ⊤ _ hF').2.2 f2).2.1 1 g (map_one _) fun i j =>
      ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
    rw [C_1, one_mul] at w207706
    have hT : v970510 (w547636 g.val (map (algebraMap k E) F)) := by
      intro K _ _ O _ h hO hh i j
      have hK := ((w537204.w547636 s N E _).2.2.2.2.2.1 K (algebraMap E K)).2.2.2.2 d hG
      have w816711 := ((fl s N n d a b E ⊤ _ hG).2.2 w207706).2.2 K O (by
        ext x
        exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => hO x⟩)
      have w337210 := ((fl s N n d a b K O _ hK).2.2 w816711).1
      refine ((sf s N n d a b K O _ 1 h ha hd hK w816711 ?_).2 rfl i j).1
      rw [Units.val_one, C_1, one_mul, hh]
      exact w337210
    rw [hu E _ Z (left_ne_zero_of_mul w880555) hG hT w512847 h2, ht E _ y (right_ne_zero_of_mul w880555) hG hT h1]
    simp
  refine w740558.w594809 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff α) fun y hy => ?_
  funext q
  have h1 : w393319 (Matrix.of fun i j => y (i, j)) F = 0 := eq_zero_iff.2 fun α =>
    ((w537204.w547636 s N k F).2.2.2.2.2.2.1 (Matrix.of fun i j => y (i, j)) (fun _ => α) q).trans (hy α)
  have h2 := hY _ (by rw [← mm.2.1, h1, map_zero])
  exact (map_eq_zero (algebraMap k E)).1 (congrFun (congrFun h2 q.1) q.2)

end w675311
