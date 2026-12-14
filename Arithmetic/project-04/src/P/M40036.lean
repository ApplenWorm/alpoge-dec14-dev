import P.M74246
import P.M66878
import P.M42227

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w548518)

theorem w840289 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := w840289 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem w192609 : w523302 := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have w710219 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have w699658 : T.k ≤ K.Q := h.k.trans w710219
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (w439130.G.w036615 T.dep) ≤ Fintype.card T.ι * T.n :=
          w541061.w539704 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => w756867 (r.K T.o)).sum :=
          w840289 _ _ fun r _ => w548518 _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := w699658
  · have w693142 := h.wf.rule r hr
    have hK := w693142.2.1
    unfold w439130.v922959.K at hK
    rw [w689164.w103885] at hK
    have hc : (w439130.w667447.c r.ω r.γ : w439130.w667447 T.ι T.V).v364617 T.k := ((w689164.w902125 _ _).1 hK.1).1
    have hS : (w439130.w667447.t r.z r.T r.θ : w439130.w667447 T.ι T.V).v364617 T.k := by
      have h1 := w693142.1
      unfold w439130.v922959.S at h1
      exact (w689164.w902125 _ _).1 h1
    simp only [w439130.w667447.v364617] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have w225198 := w693142.2.2 f hf
    have ht : (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ) : w439130.w667447 T.ι T.V).v364617 T.k :=
      (w541061.w831984 T h.wf r hr).2 f hf |>.2
    simp only [w439130.w667447.v364617] at ht
    have hN : 0 < s.N := s.w161285
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast w699658
      linarith [hS.2.1, ht.2.2]
    refine ⟨w225198.1, mul_nonneg w225198.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N w225198.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end w439130.E.w816080
