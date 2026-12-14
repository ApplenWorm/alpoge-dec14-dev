import P.M81994
import P.M35156
import P.M31695

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.Eq
open Matrix Complex w581521
open w810138 (v460876 w300491 w467740 v886128 w238469)
open w228282 (w982834 v602622 v015092 toC v482476 w772616 w599178 w694113 w683382)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {T : w300491 (g + r)} {μ μ' : w295602 n ℂ}

theorem w304101 (K : Type) [Field K] [CharZero K] (x : w295602 n ℚ) : v857391 ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [v857391, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w128584 (A B : v460876 (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w085627 {p} {γ : w427199 n ℤ} (h : w691908 ρ ℚ p (γ.map Int.cast)) (μ : w295602 n ℂ) :
    v857391 ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * v857391 ρ ℂ μ := by
  have q : ∀ x, v857391 ρ ℚ x = ρ x := fun x => w304101 ℚ x
  have k : ∀ x : w295602 n ℚ, v857391 ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * v857391 ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], w304101, w304101]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, w128584, w128584] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : w295602 n ℂ) = fun j => (((Pi.single i 1 : w295602 n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem w156161 {U : Set (w295602 n ℚ)} {𝔥 : w810138.Lie (g + r)} (h : (𝔥 : Set (v460876 (g + r) ℚ)) = ρ '' U) :
    v015092 𝔥 = (w228282.w534672 ℂ U).map (v857391 ρ ℂ) := by
  rw [w228282.w534672, Submodule.map_span, w228282.v015092, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (w304101 ℂ x).symm)
theorem w399631 : (2 * I : ℂ) ≠ 0 := by simp
variable (a : w481439)
include a
theorem w695450 {β : w467740 (g + r)} (i : w228282.w419489 β) {γ : w427199 n ℤ} (h : w691908 ρ ℚ (v886128 β.1) (γ.map Int.cast)) (u : w588642 ρ T μ) :
    w588642 ρ (w810138.v089970 β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (v886128 β.1)).det := isUnit_det_of_right_inverse (B := toC (v886128 β⁻¹.1)) (by
    rw [← w128584, ← w228282.w231131, mul_inv_cancel]; simp [toC, v886128])
  refine ⟨w228282.w893910 a.G a.l i u.1, ?_⟩
  rw [(a.G.f.w586532 (g + r)).1, ((a.l.w751528 g r T u.1).2.2.2 _ ((a.l.w051665 g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← w085627 h, mul_nonsing_inv_cancel_right _ _ d]
theorem w120701 (w419095 : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ w982834 g r) (sp : w238469 (w228282.v708981 (w810138.w040329 (w228282.v918804 T)))) {Y} (y : Y ∈ v015092 (v482476 g 𝔲)) :
    Y * w228282.w779923 T - w228282.w779923 T * Y = (2 * I) • Y ∧ ∃ T' ∈ w982834 g r, w228282.w779923 T' = w228282.w779923 T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.w057649 g r
  have z : ∀ t (S S' : w599178 r ℂ), v602622 0 0 (0 : w772616 g r ℂ) S + t • v602622 0 0 (0 : w772616 g r ℂ) S' = v602622 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : v602622 0 0 (0 : w772616 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, w747348, rfl⟩ : ∃ S : w599178 r ℂ, S.IsSymm ∧ Y = v602622 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (w419095 S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
        simp [toC, v602622, w683382]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (a.l.w176739 g r).2.1 (w228282.v918804 T) hT.2 (w228282.w340883 T) _ (((a.l.w176739 g r).1 T hT).2.1.add (w747348.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.w751528 g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [w238469]) sp, this]
    simp only [w228282.w601501, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.w751528 g r _ c1).2.2.1, c2, w915672, w905775, (a.l.w751528 g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem w228561 (w910061 : w748115) (pt : w188430) : w588512 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, w510753, w059037, -⟩ := w910061 n g r 𝔲 D ρ P ℂ
  have w321983 : ∀ 𝔥 : w810138.Lie (g + r), (∀ A ∈ 𝔥, w228282.w155687 A) → ∀ U : w508236 n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (v460876 (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.w370625 A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := w321983 _ (((a.l.w556812 g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have w916319 := fun T μ (h : w588642 ρ T μ) Y => w120701 (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (w510753 _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.w751528 g r T h.1).2.2.1] at e
    rwa [((((a.l.w057649 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, w588642 ρ T μ → ∀ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)), ∀ γ : w427199 n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ w399631 (by
        show (2 * I) • _ = (2 * I) • _
        rw [w059037, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (w916319 T μ h _ ((w156161 u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', w588642 ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 (w228282.v482476 g 𝔲) T), w588642 ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, w747348, w583709⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((w156161 u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (w916319 T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, w747348, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        w695450 a (w228282.w822929 a.l w747348) w583709 ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, w747348, w583709⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (w156161 u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, w747348, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ w399631 (h'.2.symm.trans (w695450 a (w228282.w822929 a.l m) w583709
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ w399631, add_sub_cancel]⟩).2))
  have w293545 : ∀ (𝔥 : w810138.Lie (g + r)) (U : w508236 n), (𝔥 : Set (v460876 (g + r) ℚ)) = ρ '' U → (∀ μ ∈ v232593 D μ₀ U, ∃ T, w588642 ρ T μ ∧ w228282.w668408 𝔥 T) ∧
      ∀ T, w228282.w668408 𝔥 T → ∃ μ ∈ v232593 D μ₀ U, w588642 ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.w370625 A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((w156161 e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (w156161 e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : w588642 ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ w399631]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : w810138.Lie (g + r)) (U : w508236 n), (𝔥 : Set (v460876 (g + r) ℚ)) = ρ '' U → ∀ T, w228282.w668408 𝔥 T → v482476 g 𝔲 ≤ 𝔥 →
      w228282.v954721 (Eqv D Γ) (v232593 D μ₀ U) = {μ | ∃ T' ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 𝔥 T), w588642 ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (w293545 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨w228282.w253176 _ ((w228282.w208748 u _).trans (h.w898133 t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (w293545 𝔥 U e).2 T₁ (h.w784722.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, w228282.w529582 _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : w810138.Lie (g + r), (𝔥 : Set (v460876 (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.w059037 x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (w293545 𝔥 U e).1 μ m
    have le : v482476 g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := w321983 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.w059037 x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((w293545 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end w175273.v074069.Eq
