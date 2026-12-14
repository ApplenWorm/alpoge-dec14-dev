import P.M10177
set_option autoImplicit false

namespace w740347.w886707
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal
noncomputable section
variable {σ : w816080} {ι : Type}

theorem w385375 (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι w687479) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := w761834 (R := σ.I → w687479) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.w940832 _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => w687479) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.w041691 (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.w940832 (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => w687479) i) _ G).trans ?_
    rw [e2]; rfl
theorem w884852 (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι w687479, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => w761834 g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, w385375 g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.w647756.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem w764116 (D : v930451 σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (v987712 D.F z j) i) = v987712 (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => w385375 (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.w691645 i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem w998513 [Finite ι] (z : σ.I → ι → w687479) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → w687479) : σ.Q), (eventually_all.2 fun j => σ.w992459 fun i => z i j).mono fun _ => funext⟩
theorem w159449 [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → w687479), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ w001567 σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => w884852 g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.w940078 h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.w075572 (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.w647756).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.w075572 (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem w361950 (D : v930451 σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → w687479), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ w001567 σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, v987712 (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := w159449 D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := w998513 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, w087246, w105579, w358612, w862949⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, w623717 D.maps v.2⟩).and (w764116 D w)))).exists
  rw [w862949, w105579] at w358612
  exact w087246 fun _ => w358612
theorem w363654 (D : v930451 σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → w687479) → ℝ)
    (hs : ∀ i (c : w687479) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ w001567 σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (v987712 D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := w361950 D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (v987712 (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (v987712 (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, w456038, w475049⟩ := (Finset.range n).exists_max_image (fun k => h i ((v987712 (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, w475049 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (v987712 (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 w456038)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact w475049 m (Finset.mem_range.2 l)
    · exact w475049 _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := w998513 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, w764116 D w] with i w087246 w105579 w358612
  rw [w358612, w105579]
  exact w087246.2

end
end w740347.w886707
