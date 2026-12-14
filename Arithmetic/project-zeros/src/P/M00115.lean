module

public import P.M63279
public import P.M13094

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w032252

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v468098.v717220

variable {w : w178017} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem w617832 (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ w014484 σ₁ σ₀}, w889322 w (ZMod (w313276 q q' k.1.1)))
    (F₁ : ∀ α, w889322 w (ZMod (q α))) :
    w623087 (push (v663963 (w463641 N q q') (w105186 N q q')
        ((w889322.box (w889322.v361912 F₀) (w889322.v361912 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ w014484 σ₁ σ₀} => F₁ k.1.1)).v663963
          (w967665 N (w014484 σ₁ σ₀) q (w313276 q q')) (w466073 N (w014484 σ₁ σ₀) q (w313276 q q')))))
      (w889322.v361912 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := w264918 (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hUX.symm⟩
  rw [w870069 _ X U w651203]
  set b : w131897 → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (w920300.w686745 N (w014484 σ₁ σ₀) q (w313276 q q') k) :=
    fun o => w463641 N q q' (v908891 X U o)
  have w105713 : w369767 b := w723595 (w105186 N q q') _ w651203
  set Z₂ := fun o => (w920300.w967665 N (w014484 σ₁ σ₀) q (w313276 q q') (b o)).1
  set Z₃ := fun o => (w920300.w967665 N (w014484 σ₁ σ₀) q (w313276 q q') (b o)).2
  have w512847 : w369767 (v908891 Z₂ Z₃) := w466073 N (w014484 σ₁ σ₀) q (w313276 q q') b w105713
  obtain ⟨w938864, w935757, hI⟩ := w250976.1 w512847
  have w764905 : ∀ o (k : σ₁ × Fin N), Z₃ o (w030951 N k) = X o k := by
    intro o k
    exact w617338 (w482246 N q q' k.1 k.2) (X o k)
  have w990265 : w704569 X Z₃ := by
    intro ω ω' h
    funext k
    rw [← w764905 ω k, ← w764905 ω' k, h]
  have hY : ((w889322.box (w889322.v361912 F₀) (w889322.v361912 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ w014484 σ₁ σ₀} =>
      F₁ k.1.1))).Y (v908891 Z₂ Z₃) = (w889322.v361912 F₀).Y Z₂ ⊞₂
        (w889322.v361912 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ w014484 σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (w831599 X ((w889322.box (w889322.v361912 F₀) (w889322.v361912 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ w014484 σ₁ σ₀} =>
      F₁ k.1.1)).Y (v908891 Z₂ Z₃))) _ ≤ 0
  rw [hY, w106827 hI w990265 (w755866 w.A.prod ((w889322.v361912 F₀).mean Z₂ w938864))
    ((w889322.v361912 F₀).fix Z₂ w938864) ((w889322.v361912 _).fix Z₃ w935757)]
  obtain ⟨w721131, hindep⟩ := w834876.1 w935757
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨w755866 w.A.prod ((F₁ k.1.1).mean _ (w721131 k)), (F₁ k.1.1).fix _ (w721131 k)⟩
  have w795422 : (w889322.v361912 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ w014484 σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (w889322.v361912 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change w381257 Finset.univ _ = w381257 Finset.univ _
    rw [← Finset.map_univ_equiv (w030951 (σ₀ := σ₀) N),
      w368836.w200271 w209780 (w030951 N).toEmbedding fun k _ => hmem _]
    refine w660159 fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (w030951 N k)) = _
    simp only [w764905]
  have hfix : w831599 X ((w889322.v361912 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (w889322.v361912 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    v767560.w999090 ((w140289 X).1.w014900 (w140289 X).2) ((w889322.v361912 _).fix X hX)
  rw [w795422, hfix, dist_self]

end w920300.v468098.w032252
