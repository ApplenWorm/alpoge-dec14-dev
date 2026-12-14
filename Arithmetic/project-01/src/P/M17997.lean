import Mathlib
import P.M34023
import P.M02447
import P.M29894
import P.M13778

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.B

open Filter Topology MvPolynomial
open w211692.Z (w964983 w091487)

noncomputable section

theorem w910366 {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def w934739 (s : w091487) : w964983 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : w091487 => ℂ) s).comp w964983.val

theorem w952231 (s : w091487) (f : w964983) : w934739 s f = (f : w091487 → ℂ) s := rfl

theorem w644857 {f g : w964983} (h : ∀ s, w934739 s f = w934739 s g) : f = g := Subtype.ext (funext h)

theorem w677782 [IsDomain w964983] {f : w964983} (s : w091487) (hs : w934739 s f ≠ 0) : algebraMap w964983 (FractionRing w964983) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective w964983 (FractionRing w964983))).1 h, map_zero])

def w739481 (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) : w964983 := ⟨_, (w211692.Z.w387935 _ z.2 hz).1⟩
def w073342 (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) : w964983 := ⟨_, (w211692.Z.w387935 _ z.2 hz).2.1⟩
def w564532 (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) : w964983 := ⟨_, (w211692.Z.w387935 _ z.2 hz).2.2.1⟩
def w688199 (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) : w964983 := ⟨_, (w211692.Z.w387935 _ z.2 hz).2.2.2.1⟩
def w301067 : w964983 := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem w483558 (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) (s : w091487) :
    w934739 s (w739481 z hz) = w563421 z s := rfl

theorem w630181 [IsDomain w964983] (w109557 : Derivation ℂ (FractionRing w964983) (FractionRing w964983))
    (hD0 : ∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = w211692.Z.v409239 f ∧
      w109557 (algebraMap w964983 (FractionRing w964983) f) = algebraMap w964983 (FractionRing w964983) g)
    (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) :
    w109557 (algebraMap w964983 (FractionRing w964983) (w073342 z hz)) = w109557 (algebraMap w964983 _ (w739481 z hz)) *
             (algebraMap w964983 (FractionRing w964983) (w073342 z hz) ^ 2 - algebraMap w964983 _ (w564532 z hz)) ∧
      w109557 (algebraMap w964983 (FractionRing w964983) (w564532 z hz)) = w109557 (algebraMap w964983 _ (w739481 z hz)) *
        (4 * (algebraMap w964983 (FractionRing w964983) (w073342 z hz) * algebraMap w964983 _ (w564532 z hz) -
          algebraMap w964983 _ (w688199 z hz))) ∧
      w109557 (algebraMap w964983 (FractionRing w964983) (w688199 z hz)) = w109557 (algebraMap w964983 _ (w739481 z hz)) *
        (6 * (algebraMap w964983 (FractionRing w964983) (w073342 z hz) * algebraMap w964983 _ (w688199 z hz) -
          algebraMap w964983 _ (w564532 z hz) ^ 2)) := by
  have h5 := (w211692.Z.w387935 _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (w739481 z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (w073342 z hz)
  obtain ⟨w430843, hgq, hq⟩ := hD0 (w564532 z hz)
  obtain ⟨w779923, hgr, hr⟩ := hD0 (w688199 z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (w073342 z hz ^ 2 - w564532 z hz) := w644857 fun s => by
      simp only [map_mul, map_sub, map_pow, w952231]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : w430843 = gt * (4 * (w073342 z hz * w564532 z hz - w688199 z hz)) := w644857 fun s => by
      simp only [map_mul, map_sub, map_ofNat, w952231]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : w779923 = gt * (6 * (w073342 z hz * w688199 z hz - w564532 z hz ^ 2)) := w644857 fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, w952231]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem w749747 [IsDomain w964983] (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) (s0 : w091487) :
    algebraMap w964983 (FractionRing w964983) (w564532 z hz) ^ 3 - algebraMap w964983 _ (w688199 z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine w677782 s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((w211692.Z.w387935 _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem w943003 [IsDomain w964983] (z : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) (s0 : w091487) (w399938 : w964983)
    (w261566 : ∀ s, (w399938 : w091487 → ℂ) s = w211692.w478872 ((z : w091487 → ℂ) s)) :
    1728 * algebraMap w964983 (FractionRing w964983) (w564532 z hz) ^ 3 /
      (algebraMap w964983 (FractionRing w964983) (w564532 z hz) ^ 3 - algebraMap w964983 _ (w688199 z hz) ^ 2) =
        algebraMap w964983 _ w399938 := by
  have hxj : 1728 * w564532 z hz ^ 3 = w399938 * (w564532 z hz ^ 3 - w688199 z hz ^ 2) := w644857 fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, w952231, w261566]
    have h4 := ((w211692.Z.w387935 _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((w211692.Z.w387935 _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [w211692.w178212] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (w749747 z hz s0)]
  have := congrArg (algebraMap w964983 (FractionRing w964983)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end w510821.B
