module
public import P.M77324

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private lemma w750524 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ w146181 K d H k := by
  unfold w146181 w537312 w186176
  omega

private lemma w558371 {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem w245126 : w393288 := by
  intro w968821 w912463 K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * w493095 f.natDegree H) with w954161
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (w750524 K _ _ _).trans hN
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := w968821 K hK f hf H hH k hk 0 (4 * 4 ^ (k * w493095 f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ w378734 f k := by
    have := w912463 f hf H hH k hk hloc
    simpa [w057405, w954161] using this
  have hb : ((4 * 4 ^ (k * w493095 f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [w954161]; ring
  rw [hb] at hbound
  have w800715 := (abs_le.mp hbound).1
  have w328243 := w558371 hT
  have hpos : (0 : ℝ) < w240557 f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at w800715
    nlinarith
  have hcard : 0 < w240557 f k N N := by exact_mod_cast hpos
  unfold w240557 at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end w387988.w703637
