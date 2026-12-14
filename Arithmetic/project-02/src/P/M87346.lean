import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w344050 : w108995 := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have w544947 := k.w453110 hb
  have := hb.v951725
  obtain ⟨⟨w702372, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨w586492, g1⟩, -⟩ := hh n d hd
  have w138154 := hI.w482450 F _ rfl ι s s0
  obtain ⟨Z₁, w617143, h1⟩ := w138154.w688782 _ _ u0
  obtain ⟨Z₂, w020316, h2⟩ := w138154.w688782 _ _ w702372
  obtain ⟨Z₃, w209388, h3⟩ := w138154.w688782 _ _ w586492
  obtain ⟨w044940, w574720, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ w044940, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ w044940, by simp [w617143, w020316, w209388, w574720], fun l hl => ⟨l, hl, trivial⟩⟩
  have w182631 := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, w220534 Ω (l i) * s i = σ at w182631
  obtain ⟨w118748, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, w042049⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := w138154.fibre
  choose ψ hψ w680730 w572745 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : w877358 Ω F, {n | ∃ i, s i ≠ 0 ∧ y.v121985 (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.v121985 (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have w594817 : ∀ (y : w877358 Ω F) i, y.v494659 (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : w877358 Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.w482450.w907986 Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.v121985 (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (v964276 Ω σ + w574403 Ω s) y := fun y => by
    have : y.v494659 (low s y) σ := hσ ▸ y.w479887 k.w482450.w252861 _ _ _ fun i _ => by
      simpa using y.w058150 k.w482450.w633397 (y.w133803 k.w482450.w041664 _) (w594817 y i)
    rw [Finsupp.add_apply, v432712 k.w482450.w907986 w118748, w574403, v211053.w436091 _ fin]
    linarith [(y.w428718 w118748).1 this]
  have dg : ((w574403 Ω s).v957260 : ℝ) = (v964276 Ω σ + w574403 Ω s).sum fun _ c => (c : ℝ) := by
    have : (v964276 Ω σ + w574403 Ω s).v957260 = (w574403 Ω s).v957260 := by rw [v211053.w763942, k.w482450.w962636 Ω F σ w118748, zero_add]
    rw [← this, v211053.v957260, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := v964276 Ω σ + w574403 Ω s with hA
  have w942729 : ∀ y ∈ A.support, v114827 ((A y : ℝ) • ψ y) := fun y _ =>
    w544947.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := w544947.w327158.v078602 w544947.both A.support _ w942729
  have le := w544947.w327158.mono w544947.both s1 hz fun b => by
    obtain ⟨μ, w087246, w105579⟩ := w182631 b
    rw [w218967, ← hs, ← hA, Finsupp.sum] at w105579
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (w572745 y b μ w087246) (by exact_mod_cast pos y)).trans w105579
  rw [s2, Finset.sum_congr rfl fun y _ => w544947.w327158.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * v463997 (ψ y) = 3 * A.sum (fun y c => c * v818239 L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * v818239 L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * v818239 L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * w680730 y
  rw [u1, v211053.w276862] at p1
  rw [l1, v211053.w276862] at p2
  rw [g1, v211053.w276862] at w042049
  rw [dg] at p0
  push_cast at p1 p2 w042049
  simp only [v516306, w809109, w930378, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - w042049

end w439130.w893729.v024315
