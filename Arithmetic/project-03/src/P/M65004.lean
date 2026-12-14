module
public import P.M60685

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

theorem w048646 [w523590 w091031 w084172] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental w091031 (R.v711957 x))
    (hK : adjoin w091031 (Set.range fun f : K => R.v711957 (algebraMap K L f)) = ⊤) :
    Submodule.span w091031⟮R.v711957 x⟯ (Set.range fun f : K => R.v711957 (algebraMap K L f)) = ⊤ := by
  have := w275895 hx
  set S := Set.range fun f : K => R.v711957 (algebraMap K L f)
  have hmul : ∀ {a b : w084172}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.w307955 hf hg]⟩
      · exact ⟨0, by simp [R.w162003 hg]⟩
    · exact ⟨0, by simp [R.w162003 hf]⟩
  have w313712 : (1 : w084172) ∈ S := ⟨1, by simp⟩
  let M : Submonoid w084172 := ⟨⟨S, hmul⟩, w313712⟩
  have htop : adjoin w091031⟮R.v711957 x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin w091031 S := hK ▸ IntermediateField.mem_top
    have hle : adjoin w091031 S ≤ (adjoin w091031⟮R.v711957 x⟯ S).restrictScalars w091031 :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set w084172) from rfl, Submonoid.closure_eq] at h
  exact h

theorem w595652.w132233 [w523590 w091031 w084172] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.w595652 (algebraMap K L x))
    (hK : adjoin w091031 (Set.range fun f : K => R.v711957 (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := w275895 hx.transcendental
  set S := Set.range fun f : K => R.v711957 (algebraMap K L f)
  obtain ⟨b, w418262, w477261, hli⟩ := exists_linearIndependent w091031⟮R.v711957 (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have w713276 : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := w477261.trans (w048646 hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (w418262 (e j).2).choose
  have hy : (fun j => R.v711957 (algebraMap K L (y j))) = fun j => ((e j : b) : w084172) :=
    funext fun j => (w418262 (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.w162003 h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : w084172)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, w477261]
    exact w048646 hx.transcendental hK

theorem w595652.w631965 [w523590 w091031 w084172] {x : L} (hx : R.w595652 x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.w012146 x y := by
  obtain ⟨n, y, h⟩ := w595652.w132233 (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.w337694 z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem w920838.w631965 [w523590 w091031 w084172] {K : Type} [Field K] [Algebra K L] (h : R.w920838 K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.w500693
  exact ⟨x, hx.w132233 h.w477668⟩

theorem w595652.w320792 [w523590 w091031 w084172] {x y : L} (hx : R.w595652 x) (hy : y ∈ R.W)
    (hgen : adjoin w091031 {R.v711957 x, R.v711957 y} = ⊤) :
    R.w012146 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := w275895 hx.transcendental
  have htop : w091031⟮R.v711957 x⟯⟮R.v711957 y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := w091031), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral w091031⟮R.v711957 x⟯ (R.v711957 y) := .of_finite _ _
  have w795580 : (minpoly w091031⟮R.v711957 x⟯ (R.v711957 y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.v711957 y ^ (j : ℕ) := by
    rw [← w795580]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.v711957 (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.v711957 y ^ (j : ℕ) :=
    funext fun j => R.w953031 _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem w595652.w021604 [w523590 w091031 w084172] {x : L} (hx : R.w595652 x)
    (hs : w903725 w091031 (R.v711957 x)) :
    ∃ y ∈ R.W, R.w012146 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := w275895 hx.transcendental
  have : Algebra.IsSeparable w091031⟮R.v711957 x⟯ w084172 := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element w091031⟮R.v711957 x⟯ w084172
  obtain ⟨y, hy, rfl⟩ := R.w337694 α
  refine ⟨y, hy, hx.w320792 hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end v760493

end w439130.w250134
