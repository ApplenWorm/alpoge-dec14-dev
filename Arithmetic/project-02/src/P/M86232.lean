import P.M08963
import P.M08551

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w107708 : w254041 := by
  intro G _ C w351783 r l X w P hP N hN c hc he
  have co := w.tov144735
  let S : Set ℝ := {x | ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ w351783 ∧ x = l A A / k ^ (r + 1)}
  have hb : BddAbove S := ⟨l P P, by
    rintro _ ⟨A, hA, k, hk, h, rfl⟩
    have h1 : k • P - A ∈ w351783 := by convert co.w046127 _ h _ (co.w215139 (co.sub hN) k) using 1; module
    have h2 := w.mono A hA _ (co.v891801 hP hk) A hA _ (co.v891801 hP hk) h1 h1
    rwa [w.hom P hP P hP k k hk hk, ← pow_succ, ← div_le_iff₀' (by positivity)] at h2⟩
  have hX : l X X / c ^ (r + 1) ∈ S := ⟨X, w.mem, c, hc, he, rfl⟩
  have h0 : 0 < sSup S := (div_pos (w.pos X w.mem X w.mem) (by positivity)).trans_le (le_csSup hb hX)
  refine ⟨sSup S, h0, fun η hη => ?_, fun A hA B hB k hk h => ?_⟩
  · obtain ⟨_, ⟨A, hA, k, hk, h, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ⟨_, hX⟩ (sub_lt_self (sSup S) hη)
    exact ⟨A, hA, k, hk, h, (le_div_iff₀ (by positivity)).1 h1.le⟩
  by_contra! w573381
  obtain ⟨θ, h1, h2⟩ := exists_between w573381
  obtain ⟨n₀, h3⟩ := w700175.v054060 (f := fun x => sSup S * (k + c * x) ^ (r + 1)) (by fun_prop) (θ := θ) (by simpa)
  obtain ⟨n, hn, -, A', hA', h4, h5⟩ := w.w907786 A hA B hB θ (le_trans (by positivity) h1.le) h2 n₀
  obtain ⟨w911673, h7⟩ := h3 n hn
  have w376869 := le_csSup hb ⟨A', hA', n * k + c, by omega,
    by convert co.w046127 _ (co.w046127 _ (co.w215139 h n) _ he) _ h4 using 1; module, rfl⟩
  have w004267 : (k + c * (n : ℝ)⁻¹) = (n * k + c) / n := by field_simp
  rw [w004267, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos w911673 _)] at h7
  rw [div_le_iff₀ (by positivity)] at w376869
  push_cast at w376869
  linarith

end w439130.w034418.v610620
