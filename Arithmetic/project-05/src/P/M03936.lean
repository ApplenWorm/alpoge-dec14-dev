module
public import P.M54019
public import P.M05425
public import P.M67905

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w883088

def w689550 (ω : w473788 ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.v080867 a o x D
  map_add' D D' := by funext a; simp [w473788.v080867, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [w473788.v080867, Finset.mul_sum, mul_left_comm]

theorem w205065 {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (w573381 : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem w573381
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem w497284 (ω : w473788 ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.v080867 a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.v080867 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := w671996.w741882 (C := K) hgen
  obtain ⟨bas, w156263⟩ := w671996.w996701 (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have w354342 := w973886 (M := M) hy (fun i => bas i) w156263 D
  have hsum : (fun a => ω.v080867 a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.v080867 a o ξ (bas i)) := by
    funext a
    simp only [w473788.v080867, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => w075495 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => w354342 (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := w205065 (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end w883088

namespace w473788.w606158
variable {ω : w473788 ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem w574982 (G : ω.w606158) (hρ : v178736 ρ) {P : G.v294081 K} {p : G.v294081 E}
    (h : P.w440010 E p) : P.w440010 E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.w508735 hρ (IsScalarTower.toAlgHom k E K) (v294081.w627354 p)
  obtain ⟨u, -, hrep⟩ := hm.w317189 (v294081.w627354 (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, w883088.w465852 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    w883088.w075495 (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem v999108 (G : ω.w606158) (hρ : v178736 ρ) (t : G.v294081 E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.v708928 hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.v439727 hρ _ h1

end w473788.w606158

theorem w512598 : w883088 := by
  intro k _ _ r ι ρ hρ ω G w217862 E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have w185869 : ∀ D : Derivation E K K, (fun a => ω.v080867 a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let w091210 := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (w091210 j : Fin ω.g → E)
  have hu : LinearIndependent E u := w091210.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have w152904 : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨w091210.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (w091210.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := w883088.w384627 k E K K
  have w717890 : P.w440010 E P := fun _ _ _ h => h
  have hPs := G.w574982 hρ hs
  have S1 := G.w897823 hρ i i' hi w717890 hPs
  have w649985 := G.w897823 hρ i i' hi hp hq
  obtain ⟨b, δ, x, w256083, hx, w943137, hxc, -⟩ := S1.w196662 hρ
  have w229497 : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let w943003 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let w616670 : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).v753664 fun l => (F.val.restrictScalars k) (w943003 l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).v753664 fun l => (F.val.restrictScalars k) (w616670 l) :=
      G.w508735 hρ (IsScalarTower.toAlgHom k E K) (w473788.v294081.w627354 (-s))
    obtain ⟨z, hz, -⟩ := G.w518514 (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) w943003 w616670 hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, w995904⟩ := hz.w317189 hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun w995904 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun w995904 l]
    exact mul_mem hcF (z l).2
  have w790760 : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let w811247 : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have w191601 : IntermediateField.adjoin E (Set.range w811247) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have w916902 : ω.w402805 b w811247 := ⟨w943137.1, Subtype.ext w943137.2.1, fun i => Subtype.val_injective
      ((w883088.w075495 (L.val.restrictScalars k) w811247 (ρ i)).symm.trans (w943137.2.2 i))⟩
    let W := w883088.w689550 (E := E) ω b w811247
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := w217862 L b w811247 w916902 (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact w671996.w715105 D (S := Set.range w811247)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, w191601 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range w811247)))
    have w094650 : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => w883088.w205065 u (w152904 j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.w402805 o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (w883088.w075495 (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have w857003 : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, w027689⟩ := w671996.w924966 (C := L) (K := K₂) D
      have w146387 := G.w508735 hρ (i.restrictScalars k) hP
      have w376242 := G.w508735 hρ (i'.restrictScalars k) hP
      have w619250 : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.v080867 a o (fun l => i (ξ l)) D₂) - fun a => ω.v080867 a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b w146387 w376242 w256083 (hc i) (hc i') w943137 a (D₂.restrictScalars k))
        simp only [W, w883088.w689550, LinearMap.coe_mk, AddHom.coe_mk, w473788.v080867, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (w883088.w075495 (L.val.restrictScalars k) w811247 _).symm
        · exact (w027689 (w811247 l)).symm
      rw [w619250]
      exact w094650 (Submodule.sub_mem _ (w883088.w497284 ω o ξ hgen e w185869 i D₂)
        (w883088.w497284 ω o ξ hgen e w185869 i' D₂))
    have h1 := w883088.w217085 (M := K₂) w191601 W hW u w857003
    have h2 := w883088.w097373 hgen (w883088.w689550 (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (w883088.w205065 (M := K) e (w091210 j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [w229497, IntermediateField.topEquiv.trdeg_eq]; exact w790760
  have w831177 := S1.w025440 w256083 hx w943137.2.1 hxc.2.1 ht
  have w672972 := G.w487056 hρ (w831177.trans w649985) (-s)
  simpa only [map_neg, G.v999108 hρ, sub_neg_eq_add, sub_add_cancel] using w672972

end w387988.w430892
