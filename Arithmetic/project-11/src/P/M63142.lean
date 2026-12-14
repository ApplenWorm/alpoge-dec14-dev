import P.M23956

open scoped NNReal
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w794677 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n),
  ∀ P ∈ w515762 W.scale,
  w216828 (W.w515110 P) (w927159 W.scale W.w847019) (w394330 W.scale W.w847019)
    (w682037 W.w156421 W.scale) ∧
  w560388.v307400 (W.w530544 P) (w560388.w262536 (v066965 W.scale) W.w847019) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), w369767 (fun ω α => E α ω) →
    dist (W.w530544 P E a) (W.w515110 P E a) ≤ W.w199728 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), w369767 (fun ω α => E α ω) →
    W.w515110 P (fun α ω => β α * E α ω) a = W.w515110 P E a

theorem w751418 : w794677 := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, w117811, -⟩ := W.w647818.w515110
  have w730263 := (w117811 P hlo hhi).2
  have w891988 := W.w453731 P hlo hhi
  refine ⟨?_, w891988.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [w730263]
    exact w345776 _ _ (w684300 W.w647818.w865349) fun x hx =>
      ⟨(W.w647818.mem x hx).1, (W.w647818.mem x hx).2.trans w894491⟩
  · refine (w891988.w305471 E a hE).trans_eq ?_
    rw [w453574.w199728]
    push_cast
    ring
  · rw [w730263]
    exact (𝒥 P hlo hhi).unit E _ β hE

end w403962
