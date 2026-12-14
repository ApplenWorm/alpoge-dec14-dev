module
public import P.M24525
public import P.M54223
public import P.M25690
public import P.M70646
public import P.M46406
import all P.M25690

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type} {V : w084521 hT s d Ω}
  {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (w559672 s)} {o : Ω}
  {h : w785510 V pivot A c δ o} {D : w189896 s Λ (V.X o).F}

theorem w785510.w012522.w945808 (hG : w767388 G) (hs : s.w841495 b) (hc : c ≤ b) (hD : h.w012522 D)
    {v : InfinitePlace (V.X o).F} (w573381 : h.w404215 v ∈ Λ) :
    ∀ z ∈ D.v135461 (w559672.v022429 Λ A pivot) ⟨_, w573381⟩, v z ≤ Real.exp ((w126701^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.w894684 2
  have hK : 2 ≤ K := le_max_right _ _
  have w411344 : w283597 s.w387067 * 2 ^ (s.σ.w095456 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  have hinf := h.w517418 v
  have he : (h.w404215 v).v495401 = 1 := by simp [w559672.v495401, hinf.infinite]
  have w240261 := (V.X o).w985024
  have w675054 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) w240261
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have w908073 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).w404988 i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  have key : ∀ z ∈ D.v135461 (w559672.v022429 Λ A pivot) ⟨_, w573381⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.w389306 ^ (h.w404215 v).v495401) ≤ _
        rw [he, pow_one, hD.w389306]
        linarith [w281507 v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, w573381⟩ η).w214607 (B := s.w387067)
          (D := (8 * s.σ.w095456 + 2) * s.w682452)
          (fun c => ((V.C o).w214601 hf η c).smul _) ((V.C o).w947196 η)
          s.w168852.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.w404215 v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.w431075 v a]
    · obtain ⟨N, hN, w347197⟩ := hinf.inverse
      rw [hD.M ⟨_, w573381⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.w404215 v).v495401) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (w347197 j).trans w908073
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.w638031 (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.w693291 (i := 0) hG) (hG.v564028 (hG.v764192 (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.v564028 (hG.v764192 (i := 39) (by norm_num))
    exact hG.w181104 (hG.w181104 h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (w126701^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.w775925 (k := 1) (hG.w033403 (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end w439130.w250134
