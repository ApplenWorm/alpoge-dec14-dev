import P.M45104
import P.M23697

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w494574.w570755
open w541206

private def w842511 (l : v602443) {X : Type} [TopologicalSpace X] {m : ℕ} (U : w166840 X m)
    (hU : U.w169128) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.w418478 f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.w998366 m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.w998366 m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.w998366 m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem w023768 : w530263 := by
  intro l al w986238 w309973 mm w341874 w731930 g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, w926297⟩ := w341874 g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ w178376 hU w245098 w467579 => ?_⟩
  let S := w842511 l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, w245098 r⟩
  have w107972 : ∀ x, (M.map (ρ x)).v225906 := fun x =>
    ⟨((w986238.w357698 g R M.tow569116 hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((w986238.points R g M.tow569116 hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, w731926, hy⟩ := w309973 g n (2 * g + 6) ((4 * g + 3) + 2) X S M.w658876 (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨w107972 x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have w303175 : ∀ x, w996808 (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).w767388 ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => w926297 (ρ x) (y x) (w178376 x) (w303175 x)
  refine w731930 m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (w731926 i).1.1.prodMk (w731926 i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have w926604 := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨w926604 _ (w731926 i).1.2, w926604 _ (w731926 i).2.2⟩) fun s => ⟨w107972 _, w303175 _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, w425588⟩ := w467579 σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := w425588 h₀
    obtain ⟨r, hr, -, w573381, -⟩ := hm.2
    have hnb : ¬ (M' 0).w839332 := fun ⟨T, hT, w462571⟩ =>
      w742786.w826779 w986238.w340082 hg (w573381 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (w462571 j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end w439130.w705092.w494574.w570755
