module
public import P.M04412
public import P.M02223

@[expose] public section

namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 w439130.V.v756704 w439130.V.v621234

variable {G : ℕ → ℕ}

private theorem w598102 (hG : w767388 G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w496146 (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from w598102 hG (by nlinarith)) hij b

theorem w947217 : w505106 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', w935196, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have w303536 : D' ≤ G^[2] (g + n) :=
    w935196.trans (hL.1.1 (w598102 hL.1 (by nlinarith)))
  refine ⟨D', w303536.trans ((w496146 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, w951656, he₀⟩ := elim s n (a * k) hn
  have w253093 : e₀ ≤ G^[2] (g + n + k + a) :=
    w951656.trans (hL.1.1 (w598102 hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := w598102 hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (w598102 hL.1 (by nlinarith)))
    have w491870 : D' ≤ G^[2] (g + n + k + a) := w303536.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact w598102 hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ w686030 hk => ?_⟩
  · exact (max_le (w253093.trans (w496146 hL.1 (by norm_num) _)) hsum).trans
      ((w496146 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, w795580, w640775, w817069⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (w080701.w702044 p) (Q₀ ^ a) (pow_ne_zero a w686030) (w256765 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, w795580.trans (le_max_left _ _), w640775, fun i =>
    ⟨w282860 (w817069 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (w256765 hR₀ a) (w327504 𝓜 κ hF a) (J i) (w817069 i).1
  exact ⟨R', w282860 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end w439130.V.w618655.v477383
