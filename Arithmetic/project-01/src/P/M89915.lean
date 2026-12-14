import P.M86570
import P.M69575
import P.M19575
import P.M80173

namespace w595962.v240081.w860681

open w242173.K w807688 Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem w068963 {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ w300491 A σ} (hu : w236420 t u) :
    w239205.T.v885827 u.ker :=
  v790910.w413205 K (w357067.w664428.w321856 A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem w736489 {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ w300491 A σ} (c : w874488 A.X (Fin m))
    (hu : w236420 t u) (hΛ : w239205.T.v885827 u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), w239205.T.w292459 u.ker H ϑ ∧
      ∀ z, c.w375031 (u z).v207258 (ϑ z) := by
  classical
  have w328476 : ∀ z j, ⊤ ≤ (u z).v207258 ⁻¹ᵁ c.domain j → ev (u z).v207258 (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.w614925 j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).v207258 (c.domain j) (c.ratio j i)
  let co : w123946.v209447 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have w269488 : ∀ x, ∃ j, ⊤ ≤ (u x).v207258 ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.w360555 (u x).v207258
    exact ⟨j, hj⟩
  have w130284 : w239205.T.w111766 u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := w269488 x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.w499379 _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.w499379 _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.w499379 _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [w328476 y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).v207258 (c.domain j') (c.ratio j' j),
        (hu.w499379 _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).v207258 j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, w589363, w370961⟩ := w130284.v384309 hΛ
  refine ⟨H, ϑ, w589363, fun z => ?_⟩
  obtain ⟨j, hj⟩ := w269488 z
  obtain ⟨d, d0, hd⟩ := w370961 _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, w328476 z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end w595962.v240081.w860681
