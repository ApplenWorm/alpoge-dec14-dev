import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem w580056 (G : w486896) (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) : ∃ N₀, ∀ (𝔥 : Lie (g + r)) T₀ N, w668408 𝔥 T₀ → w117227 𝔥 N →
    ∃ w643958, w117227 w643958 (N + N₀) ∧ ∀ T ∈ w982834 g r, w668408 w643958 T ↔ ∃ T' ∈ v460018 (v482476 g 𝔲) T, w668408 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.w057649 g r
  obtain ⟨N₀, γ₀, w586492, g1⟩ := (l.w269173 g r).1 (v482476 g 𝔲)
  have ce : ∀ γ : w467740 (g + r), w419489 γ → ∀ A ∈ v482476 g 𝔲, v886128 γ.1 * A * v886128 γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.w051665 g r).2.2.1 γ h
    have := (((l.w051665 g r).1 ℚ).2.2 _ ((G.f.w586532 g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [w238469])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← w231131, mul_inv_cancel]
    simp [w601501, v886128]
  refine ⟨N₀, fun 𝔥 T₀ N h ⟨γ, s1, s2⟩ => ?_⟩
  have nm := w182339 l 𝔲 h.2.1
  obtain ⟨w643958, e⟩ : ∃ w643958 : Lie (g + r), w643958.toSubmodule = (v482476 g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((v482476 g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : v482476 g 𝔲 ≤ w643958 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have w079641 : 𝔥 ≤ w643958 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.w556812 g r).2.1
  refine ⟨w643958, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ w586492 A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨w079641 a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (w819045 w079641 b.2.2) (w819045 l1 a.2)⟩⟩⟩
  obtain ⟨Y, w223984, Y', y2, w501625⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := v015092 (v482476 g 𝔲) ⊔ v015092 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : w599178 r ℂ), v602622 0 0 (0 : w772616 g r ℂ) S + t • v602622 0 0 (0 : w772616 g r ℂ) S' = v602622 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : v602622 0 0 (0 : w772616 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, w747348, rfl⟩ : ∃ S : w599178 r ℂ, S.IsSymm ∧ Y = v602622 0 0 0 S := by
    clear w501625
    induction w223984 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
        simp [toC, v602622, w683382]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (l.w176739 g r).2.1 _ hT.2 (w340883 T) _ (((l.w176739 g r).1 T hT).2.1.add (w747348.smul (I / 2)))
  have w383179 := (l.w751528 g r _ c1).2.2.1
  rw [c2, w915672, w905775, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at w383179
  have w550517 := w383179.trans (Eq.trans (by simp [v918804]) ((congrArg (· + (-1 : ℂ) • v602622 0 0 0 S) (l.w751528 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [w550517, add_sub_cancel_left]; exact Submodule.smul_mem _ _ w223984⟩, c1, h.2.1, by
    rw [w550517, ← w501625]; simpa using y2⟩

theorem w058403 {g₁ r₁ : ℕ} (s : w300491 (g₁ + r₁)) (T Δ : w300491 (g + r)) (t : ℂ) : w228578 s (T + t • Δ) = w228578 s T + t • w228578 0 Δ := by
  ext i j
  obtain ⟨i | i, rfl⟩ := (w573246 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g₁ r₁ g r).surjective j <;>
    simp [w228578]
theorem w492873 (G : w486896) (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) (g₁ r₁ : ℕ) : ∃ N₀,
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, w668408 𝔥 X → w117227 𝔥 N → ∃ w643958, w117227 w643958 (N + N₀) ∧ ∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r,
      w668408 w643958 (w228578 s T) ↔ ∃ T' ∈ v460018 (v482476 g 𝔲) T, w668408 𝔥 (w228578 s T') := by
  have hu' : ∀ S ∈ 𝔲.map (w255345 ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : w821985 ℂ (𝔲.map (w255345 ℚ r₁ r)) = (w821985 ℂ 𝔲).map (w255345 ℂ r₁ r) := by
    rw [w821985, w821985, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [w255345]
  have e2 : ∀ (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) S, w228578 s (T + v394629 g S) = w228578 s T + v394629 (g₁ + g) (w255345 ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (v394629 g S), w058403, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (w573246 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g₁ r₁ g r).surjective j <;>
        rw [w228578, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [w255345, v394629, w573246]
  refine (w580056 G l hu').imp fun N₀ h 𝔥 X N h1 h2 => (h 𝔥 X N h1 h2).imp fun w643958 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.w055765 g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.w556812 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.w556812 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

end N
end w228282
