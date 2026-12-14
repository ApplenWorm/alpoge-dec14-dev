import P.M62199
import P.M78400

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

theorem w242293 : v285448 → w287833 → w525190 := by
  intro C St n V _ _ _ G Z K
  obtain ⟨w802905, -, -, -, -, w817884, w289015, -⟩ := C.w655658 n V G Z K
  obtain ⟨-, t2, w823203, w748634, -⟩ := C.w033410 n V G Z
  obtain ⟨r1, -, w080042, -⟩ := C.D2 n V G Z
  have hN : K.w140551 K.P.N fun _ => G.N := w802905 _ (w748634 _ (by simp))
  have hh : K.w140551 K.P.h fun _ => G.h := w802905 _ (w748634 _ (by simp))
  have hL : K.w140551 K.P.L fun x => G.L (Z.g x) := w802905 _ (w748634 _ (by simp))
  have hΛ : K.w140551 K.P.Λ fun x => G.Λ (Z.g x) := w802905 _ (w748634 _ (by simp))
  refine w193701.v537254 C.w792351 C.w172155 C.w557516 C.w926895 hN hh hL hΛ
    (w193701.v584265 (w289015 _ _ _ w817884) w193701.v665726 fun x => (C.w557516 n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.w250974 x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (w080042 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.w140551 X a → G.rep (K.ι (X s)) c y = G.w745287 a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (w823203 c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (w823203 c hc y hy).2.2.2.1]

end w675311.w776185
