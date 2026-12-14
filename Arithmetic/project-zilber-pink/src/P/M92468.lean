import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem w972016 (G : w486896) (l : w326116) (b : w920562) : w718683 := fun g => w143928.mono (w143928.v873474 (b.w043067 g) (b.w817102 g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, w478944 (D.θ p) (D.θ p') → D.v657442 p' ⊆ D.v657442 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, w418514 (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.w860498 g r M c 𝒯 hg).fin
  have sp : ∀ γ, w419489 γ → ∀ p ∈ w982834 g r, D.v657442 (v089970 γ.1 p) = v089970 γ.1 '' D.v657442 p := fun γ hγ p hp => by
    rw [v974137.v657442, ← ((w120770 G l hγ (w905032 G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (w208700 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← w963817 G l (w822929 l h3) hγ h2.1, ← w963817 G l hγ (w822929 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← w963817 G l (w822929 l h1) hγ h2.1, ← w963817 G l hγ (w822929 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, w560602, w531508⟩ => ⟨W, a1, w418514 a1.1 a2 hp (w203803 e),
    a3, w560602, e' ▸ w531508⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (w203803 e))), fun γ hγ =>
      ⟨(w607611 G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, w560602, w531508⟩ => ?_⟩⟩
  have hi := w208700 l hγ
  obtain ⟨-, w747348, w583709⟩ := w607611 G b hg D hi a1.1
  refine ⟨_, w747348 a1, ⟨_, a2, w303234 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    w560602.trans w583709.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, w303234 G l hγ (w368519 hV h.1)]
    exact h.1
  · have h := w368519 a1.1 hT
    have := w531508 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((w607611 G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (w607611 G b hg D hγ (cl p hp)).2.2 w583709.symm)

theorem w343162 (G : w486896) (l : w326116) (nb : w179945) : w943397 := fun g => w143928.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : w300491 (g + r) → w300491 (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ w643958 : Lie (g' + r'),
        (∀ T, w668408 w643958 (β T) ↔ w668408 𝔥 T) ∧ ∀ N, w117227 𝔥 N → w117227 w643958 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = w573246 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [w573246]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := w300491 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, w560602, w531508, w142267⟩ := h2 p hp
  obtain ⟨γ, w747348, T, w583709, rfl⟩ := w142267.le (w884074 _ (w529582 _ (w368519 hV a1)))
  obtain ⟨𝔨, w462446⟩ := w648601 G γ 𝔥
  obtain ⟨w810668, -, w623347⟩ := w120770 G l (w822929 l w747348) w462446
  obtain ⟨-, w355749, w331617, -⟩ := w623347 T w583709.1
  obtain ⟨w643958, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (w228578 0) (fun T i j => by simp [e, w228578]) 𝔨
  replace w355749 := w355749 (w560602.w784722.1 w583709)
  refine ⟨a1, a2, w643958, (c1 _).2 w355749, c2 _ (w622667 (w810668 _ w531508) a3), fun T' _ h => ?_⟩
  obtain ⟨T', w915672, rfl⟩ := w331617.ge (w355749.w784722.2 ((c1 _).1 h))
  exact w142267.ge ⟨γ, w747348, T', w560602.w898133 (w560602.w784722.1 w583709) ▸ w915672, rfl⟩
end w228282
