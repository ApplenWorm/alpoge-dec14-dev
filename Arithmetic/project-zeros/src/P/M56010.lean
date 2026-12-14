module

public import P.M64373

@[expose] public section

open Matrix
noncomputable section
namespace w357961.w573529

variable {R T : Type} [CommRing R] [Preorder T]

def w216235 {ν ν' : Type} (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

structure w356741 {W : Type} [AddCommGroup W] [Module R W] (U : T → Submodule R W) {ν μ : Type}
    [Fintype ν]
    [Fintype μ] (a : ν → T) (k : Matrix μ ν R) (y : ν → W) : Prop where
  mem : ∀ j, y j ∈ U (a j)
  ker : v089970 W k y = 0
  lift : ∀ {ν' : Type} [Fintype ν'] (a' : ν' → T) (z : ν' → W), (∀ j, z j ∈ U (a' j)) →
    ∃ θ : Matrix ν' ν R, w216235 a' a θ ∧ ∀ {σ : Type} (s : Matrix σ ν' R) (c : Matrix σ ν R),
      v089970 W s z = v089970 W c y → ∃ l : Matrix σ μ R, s * θ = c + l * k

variable (R T) in
abbrev v893965 : Type := ∀ x : (ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2

def v746011 {ν : Type} (a : ν → T) (t : T) : Submodule R (ν → R) where
  carrier := {u | ∀ n, ¬a n ≤ t → u n = 0}
  add_mem' hu w573381 n h := by simp [hu n h, w573381 n h]
  zero_mem' _ _ := rfl
  smul_mem' c u hu n h := by simp [hu n h]

variable (R) in
def w614450 (t : T) : Submodule R (v893965 R T) := Submodule.pi Set.univ fun x => (v746011 x.1 t).map x.2.mkQ

theorem w672751 {t : T} {w : v893965 R T} :
    w ∈ w614450 R t ↔ ∀ x, ∃ u ∈ v746011 (R := R) x.1 t, x.2.mkQ u = w x := by
  simp [w614450, Submodule.mem_pi]
theorem w454267 : Monotone (w614450 R : T → Submodule R (v893965 R T)) := by
  intro t t' h w hw
  refine w672751.2 fun x => ?_
  obtain ⟨u, hu, e⟩ := w672751.1 hw x
  exact ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩
theorem w166692 [OrderTop T] : w614450 R (⊤ : T) = ⊤ := by
  refine eq_top_iff.2 fun w _ => w672751.2 fun x => ?_
  obtain ⟨u, hu⟩ := x.2.mkQ_surjective (w x)
  exact ⟨u, fun n h => absurd le_top h, hu⟩
theorem w083229 {W : Type} [AddCommGroup W] [Module R W] {U : T → Submodule R W}
    {ν μ : Type} [Fintype ν] [Fintype μ] [DecidableEq ν] {a : ν → T} {k : Matrix μ ν R} {y : ν → W}
    (hy : ∀ j, y j ∈ U (a j))
    (hk : v089970 W k y = 0) (φ : W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ : ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU : ∀ t, ∀ w ∈ U t, ∃ u ∈ v746011 (R := R) a t, Submodule.mkQ _ u = φ w) :
    w356741 U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose u hu w196696 using fun j => hU (a' j) (z j) (hz j)
  refine ⟨Matrix.of u, fun j' j h => by_contra fun hn => h (hu j' j hn),
    fun s c w890153 => ?_⟩
  have row : ∀ i, (s * Matrix.of u) i - c i ∈ LinearMap.range k.vecMulLinear := by
    intro i
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 : (s * Matrix.of u) i = ∑ j', s i j' • u j' := by
      funext j; simp [Matrix.mul_apply, Finset.sum_apply]
    have h2 : c i = ∑ j, c i j • Pi.single j (1 : R) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h3 := congrArg φ (congrFun w890153 i)
    simp only [w830422, map_sum, map_smul] at h3
    change Submodule.mkQ _ ((s * Matrix.of u) i) = Submodule.mkQ _ (c i)
    rw [h1, h2, map_sum, map_sum]
    simp only [map_smul, w196696, ← hφ]
    exact h3
  choose l hl using fun i => LinearMap.mem_range.1 (row i)
  refine ⟨l, ?_⟩
  ext i j
  have := congrFun (hl i) j
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.sub_apply] at this
  rw [Matrix.add_apply, ← sub_eq_iff_eq_add', ← this]; rfl
theorem w278811 [OrderTop T] {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T)
    (k : Matrix μ ν R) :
    ∃ y, w356741 (w614450 R) a k y := by
  classical
  set e := fun j => (Fintype.equivFin ν j : ℕ)
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin ν).injective
  set Q := LinearMap.range k.vecMulLinear
  set P := LinearMap.funLeft R R e
  set x0 := (Function.extend e a fun _ => ⊤, Q.comap P)
  have hA : ∀ j, x0.1 (e j) = a j := fun j => he.extend_apply a (fun _ => ⊤) j
  set q := fun j => x0.2.mkQ (Pi.single (e j) 1)
  have hq : ∀ j, P (Pi.single (e j) 1) = Pi.single j 1 := by
    intro j; funext i; simp [P, LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => Pi.single x0 (q j), w083229 (fun j => ?_) ?_
    ((x0.2.mapQ Q P le_rfl).comp (LinearMap.proj x0)) (fun j => ?_) (fun t w hw => ?_)⟩
  · refine w672751.2 fun x => ?_
    rcases eq_or_ne x x0 with rfl | h
    · refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, by simp [q]⟩
      rintro rfl; exact hn (hA j).le
    · exact ⟨0, zero_mem _, by simp [Pi.single_eq_of_ne h]⟩
  · funext m
    have hs : ∑ j, k m j • q j = 0 := by
      have : ∑ j, k m j • q j = x0.2.mkQ (∑ j, k m j • Pi.single (e j) 1) := by
        simp [q, map_sum, map_smul]
      rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single m 1, ?_⟩
      change _ = P _
      rw [map_sum]; simp only [map_smul, hq]
      funext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.single_apply]
    funext x
    rcases eq_or_ne x x0 with rfl | h
    · simpa [w830422, Finset.sum_apply] using hs
    · simp [w830422, Finset.sum_apply, Pi.single_eq_of_ne h]
  · simp [q, Submodule.mapQ_apply, hq]
  · obtain ⟨v, w573381, hvw⟩ := w672751.1 hw x0
    refine ⟨P v, fun n hn => w573381 (e n) (by rwa [hA]), ?_⟩
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ← hvw]; rfl
end w357961.w573529
