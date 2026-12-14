import P.M20449

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open w341306 w341306.w776185
namespace w675311.w776185
namespace w311204
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem w967247 {U : Set (E k)} {F : E k → w704041 N} (h : w577132 U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem w685666 {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (v078156 (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end w311204

theorem w456634 : w240972 → w230823 → w317489 → w100290 → w712530 → w114228 → w379531 → w458720 := by
  intro _ w855738 w093127 w097175 w072722 w057762 w222759 n N k d a b J _ U G Z ε w002935 pj w277002 Γ hΓ s hs
  subst w277002
  obtain ⟨e, γ, ho, w032096⟩ := w002935.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → w145366 a (Z t) Γ' ∧ w045006 a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (w855738 n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (w032096 t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, w415444, w968591, w592866, Φ, w785338, mv⟩ := w093127 n N k d a 0 J U G Z ε w002935 pj s hs
  obtain ⟨μ, mt, w246440⟩ := w097175 n N k d a 0 J U G Z ε w002935 pj s O Φ w968591 w415444 w592866 mv
  have w962180 := w057762 n a (E k) O Z ⟨s, w415444⟩ Φ Γ' w785338 (fun t h => (h' t (w592866 h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, w600782⟩ := mv x s w415444
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (w592866 t.2)).2 (c t) _ _ (m.w499379 t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, w415444⟩ _ w600782).1
    rw [(m.eq ⟨s, w415444⟩ _ w600782).1] at ne
    have cd := w311204.w685666 m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := w311204.w967247 (ho l S) (fun t h => (w032096 t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => w592866 (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (v078156 (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.w069869, m.w499379, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨w600782, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (w962180.and (w968591.mem_nhds w415444))
  have w924599 : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', w924599.trans w592866, _, μ, (w222759 n _ (E k) O Z Φ μ mt).1 O' w924599 o', fun t h => w246440 t (w924599 h), fun t =>
    (w072722 n a _ _ _ _ _ (hΓ s hs) (hΓ t (w592866 (w924599 t.2)))).2 _ _ (h' s hs).1 (h' t (w592866 (w924599 t.2))).1 ((le t t.2).1 _)⟩

end w675311.w776185
