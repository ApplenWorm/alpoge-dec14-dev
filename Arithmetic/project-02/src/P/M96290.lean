import P.M69668

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

namespace w364317

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem symbol (hL : w325526) (hC : w186646) (hA : w348560) (hO : w089938) (X : Frame k F) (n : ℤ)
    (z : w877358 k F → F) (hz : ∀ P : w877358 k F, P.v121985 (z P) = 1) (Y : w911996 k F (w877358 k F))
    (hc : ∀ P i q, Y.c P i q = v325187 X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = v056009 X n (v048733 X f) q) ∧
      Y.v719381 n T fun P i => P.v010477 (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, w363338⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (v048733 X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.v494659 (i - n * X.K P) g := fun P i g => by
    simp only [w911996.G, hc]
    exact w517758 hC X n (hz P) i g
  have hα : ∀ P i, P.v010477 (z P) i (f * X.D (z P)) = v325187 X (-1) (z P) P i f := fun P i => by
    simp only [v325187, zpow_neg_one, div_inv_eq_mul]
  have hB := w900915 hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← w363338] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.v121985 (v048733 X f (z P)))).toNat with w902749
  have hN : ∀ P : w877358 k F, P.v494659 (1 - N) (v048733 X f (z P)) := fun P => by
    by_cases h : P.v494659 0 (v048733 X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.v121985 (v048733 X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.v121985 (v048733 X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.v121985 (v048733 X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.v121985 (v048733 X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := v056009 X n (v048733 X f)
      map_add' := fun a b => by simp only [v056009, map_add]; ring
      map_smul' := fun c a => by
        simp only [v056009, w363338, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P w883164 g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have w112245 : P.v494659 0 (v048733 X f (z P)) := by simpa using w883164
    rw [hG, zero_sub] at hg ⊢
    exact (h3 w112245 g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [w911996.m, hc, ht]
    show v325187 X n (z P) P j (v056009 X n (v048733 X f) _) = _
    rw [h5, w363338]
  · simpa only [hα] using w589573 hL hC X z hz (-1) f

end w364317

theorem w347395 : w341198 := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : w911996 k F (w877358 k F) :=
    { c := fun P i => w364317.w098337 hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => w364317.w589573 hL hC X z hz n q
      dual := fun P i j => w364317.w866087 hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.v494659 (i - n * X.K P) q := fun P i q =>
    w364317.w517758 hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    w364317.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := w364317.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [w911996.w612512]; exact hq y hy⟩

end w439130.w902588.v581810
