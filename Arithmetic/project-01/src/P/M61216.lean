import P.M18148
import P.M52595

set_option autoImplicit false
noncomputable section

namespace w675311

theorem w607997 : v119115 → w005902 → v375591 := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := w590152.v485831 k L M s hM
  choose D' hD' using fun i => ((o.w643805 k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, w573381, hle⟩ := u.w769232 k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), w573381, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (w740347.w196953.J.w707046 D v) := by
    rw [w740347.w196953.J.w707046, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact w590152.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end w675311
