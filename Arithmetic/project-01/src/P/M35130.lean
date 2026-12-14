import P.M32477

set_option autoImplicit false
noncomputable section
open MvPolynomial w341306

namespace w675311.D
attribute [local irreducible] w141595 w547636 w770926 w001567

theorem w199785 : w591775 → w264219 → w233268 → w595090 → ∀ a b, 0 < a → w011840 a b → w967190.v849713 a b := by
  classical
  intro o up w855738 w731930 a b a0 w097175 N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => w855738 a b a0 w097175 s N n D K T fg
  have cl : ∀ s (z : w572068 s N (AlgebraicClosure K)), ∃ c' : Finset (w572068 s N K), ∀ F, w932775 n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      w547636 h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * w547636 γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, w932775 n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), w547636 h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (w731930 s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.w237596 K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.w547636 s N _ _).2.1, e₀, ← e, (o.w547636 s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.w547636 s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (w276638 N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (w001567 D)), fun I h ln w942729 => ?_⟩
  obtain ⟨h', w779923⟩ := up n a b K I h
  rcases o.w627781 N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, w281695, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), w001567 D (C (u : K) * w547636 g.val F) = move g (w001567 D F) := fun u g =>
    (((o.w149801 s N n D a b K _).1 (((o.w149801 s N n D a b K F).1 w281695).1 g).1).2.1 u).2.trans (((o.w149801 s N n D a b K F).1 w281695).1 g).2
  have f : w932775 n D a b T F := ⟨w281695, fun O hO => by
    obtain ⟨g, m⟩ := w779923 O (w942729 O hO)
    have ge := (((o.w149801 s N n D a b K F).1 w281695).1 g).1
    obtain ⟨u, p⟩ := ((o.w043282 s N n D a b K O _ ge.w248965).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end w675311.D
