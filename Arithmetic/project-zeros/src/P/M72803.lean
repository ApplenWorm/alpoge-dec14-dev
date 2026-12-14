module

public import P.M53332

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912.w927665
variable {L : Type*} [w694147 L]
open w919496

theorem w478441 (x : w560912 L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, v560712 (x.step a) (x.step b) < ε := by
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := w694147.w630051 (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, w619306, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, w619306, ?_⟩
  rw [w217093 (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem w521216 {S : Set L} (hS : v510590 S ⊆ S) :
    IsClosed {x : w560912 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := w166099 hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [w640794]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := w478441 p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem v826455 : IsClosed {p : w560912 L × w560912 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := w166099 ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    w166099 (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact w313745 (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end w560912.w927665
end w357961
