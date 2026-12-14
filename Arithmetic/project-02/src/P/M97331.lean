import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w522620

variable {R : Type} [CommRing R] [Algebra ℂ R]

def w956149 (H : Submodule ℂ R) (w : R) (hw : ∀ g ∈ H, w * g ∈ H) : H →ₗ[ℂ] H where
  toFun g := ⟨w * g, hw g g.2⟩
  map_add' a b := by ext; simp [mul_add]
  map_smul' c a := by ext; simp

def w375406 (H : Submodule ℂ R) (E : ℕ → Submodule ℂ R) : Submodule ℂ (ℕ → H) where
  carrier := {x | ∀ m, ((x m : H) : R) ∈ E m}
  add_mem' {a b} ha hb m := by simpa using (E m).add_mem (ha m) (hb m)
  zero_mem' m := by simp
  smul_mem' c x hx m := by simpa using (E m).smul_mem c (hx m)

def shift (H : Submodule ℂ R) (f : H →ₗ[ℂ] H) : (ℕ → H) →ₗ[ℂ] (ℕ → H) where
  toFun x m := match m with
    | 0 => 0
    | k + 1 => f (x k)
  map_add' x y := by funext m; cases m <;> simp
  map_smul' c x := by funext m; cases m <;> simp

@[simp] lemma w535229 (H : Submodule ℂ R) (f : H →ₗ[ℂ] H) (x : ℕ → H) :
    shift H f x 0 = 0 := rfl

@[simp] lemma w805719 (H : Submodule ℂ R) (f : H →ₗ[ℂ] H) (x : ℕ → H) (k : ℕ) :
    shift H f x (k + 1) = f (x k) := rfl

end w522620

open w522620 in
theorem w522620 : w457334 := by
  intro w611110 R ι _ _ _ W H A E hH hE hS w184933 hA
  classical
  let N := w375406 H E
  let S : ι → (ℕ → H) →ₗ[ℂ] (ℕ → H) := fun i => shift H (w956149 H (W i) (hH i))
  have w619914 : ∀ i, N ≤ N.comap (S i) := by
    intro i x hx m
    cases m with
    | zero => simp [S]
    | succ k => simpa [S, w956149] using hE k i _ (hx k)
  let T : ι → Module.End ℂ ((ℕ → H) ⧸ N) := fun i => N.mapQ N (S i) (w619914 i)
  have hT : ∀ i x, T i (N.mkQ x) = N.mkQ (S i x) := fun i x => rfl
  have hcomm : ∀ i j, Commute (T i) (T j) := by
    intro i j
    show T i * T j = T j * T i
    refine Submodule.linearMap_qext _ ?_
    ext x : 1
    simp only [LinearMap.comp_apply, Module.End.mul_apply, hT]
    congr 1
    funext m
    rcases m with _ | _ | k
    · rfl
    · ext; simp [S, w956149]
    · ext; simp [S, w956149, mul_left_comm]
  have w441061 : ∀ q, (∀ i, T i q = 0) → q = 0 := by
    intro q hq
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    have hx : ∀ i, S i x ∈ N := fun i => by
      have := hq i
      rw [hT, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      exact this
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro m
    exact hS m _ (x m).2 fun i => by simpa [S, w956149] using hx i (m + 1)
  let L : (H : Type) →ₗ[ℂ] ((ℕ → H) ⧸ N) :=
    N.mkQ ∘ₗ LinearMap.single ℂ (fun _ : ℕ => H) 0
  have w539986 : (A.comap H.subtype).FG := by
    refine Submodule.fg_of_fg_map_injective H.subtype H.injective_subtype ?_
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr w184933]
  obtain ⟨P, e, hP0, w627885, hP⟩ := w611110 _ ι T ((A.comap H.subtype).map L) hcomm w441061 (w539986.map L)
  refine ⟨P, e, hP0, w627885, fun w hw g hg hg1 => ?_⟩
  have hq := hP w hw (L ⟨g, w184933 hg⟩) ⟨⟨g, w184933 hg⟩, hg, rfl⟩
  have hsum : (∑ i, w i • T i) (L ⟨g, w184933 hg⟩) = 0 := by
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hT, ← map_smul, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro m
    rcases m with _ | _ | k
    · simp [S]
    · simpa [S, w956149, Finset.sum_mul, smul_mul_assoc] using hg1
    · simp [S, w956149]
  have h0 := hq hsum
  simp only [L, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h0
  simpa using h0 0

end w439130.w705092.v028199
