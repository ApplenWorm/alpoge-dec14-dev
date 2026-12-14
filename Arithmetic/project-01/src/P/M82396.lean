module
public import P.M36938
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial w439130.V.w618655 Fintype

private theorem w453477 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : w364882.w730643 g I) : w364882.w730643 g' I := by
  obtain ⟨f, hf, w477261⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (w951798 σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [v992012]⟩
  · obtain ⟨a, ha⟩ := w477261 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem w117320 : w100955 := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have w003476 : card (T.cone.θ ⊕ T.cone.η) + card (w935068 g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.w322887]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (w246527 g M) ≤ card (w935068 g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, w277345]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.w016201 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.v904578 (h.w877084 3 s) (h.w877084 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.v707039 (h.up h1 (by norm_num)) (h.v904578 h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → v992012 t P → v992012 (G' s) P :=
    fun {σ} {P} {t} ht hP => (w951798 σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.w382262.1 f), fun E => mono hsG (hT.w382262.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (w246527 g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      w951798 (Option (w935068 g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.w693887 a) e e' (T.w693887 c)) 0
    obtain ⟨-, -, hX, -⟩ := w951798 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.w693887 a) e e').1 (T.w693887 c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.w382262.2.2.2
    | some b => exact (w951798 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.w693887.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, w577065, -⟩ := hT.w961102
    exact w453477 hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, w577065⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.w961102
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end w439130.w611278.w960669
