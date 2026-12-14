import P.M87970
import P.M10256
import P.M18852
set_option autoImplicit false
namespace v805736.w446365
open Matrix Complex Set v805736.w693728 v805736.w473844 v805736.w876214
open w810138 (w300491 v460876 w467740 Lie v232593)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → w300491 g → w300491 g} {j : G → w300491 g → ℂ} {Λ Γ : Subgroup G}
  {f f' : w300491 g → ℂ} {W : Set (w300491 g)}

theorem v207764 {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', w747348, w583709⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, w462446, w810668⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f w462446 f' w747348 c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => w583709 (v ▸ z)) fun v => w810668 x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem w985584 (c : ℂ) : w232148 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem w097526 (h : w232148 𝔥 a j w Λ k f) (h' : w232148 𝔥 a j w Λ l f') : w232148 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.w609506
  obtain ⟨C', n', b'⟩ := h'.w609506
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := v009412 t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem w964112 (h : w232148 𝔥 a j w Λ k f) (h' : w232148 𝔥 a j w Λ k f') : w232148 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.w609506
  obtain ⟨C', n', b'⟩ := h'.w609506
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (v009412 t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (w115334 Y)
  have w747348 := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have w583709 := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have w462446 : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right w462446 p]
theorem w654703 : v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) ∅ :=
  w278335.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, w985584 1⟩, one_ne_zero, nofun⟩⟩
theorem w298831 (Y Z : Set (w300491 g)) (y : v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) Y) (z : v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) Z) :
    v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) (Y ∪ Z) :=
  w278335.2 ⟨union_subset (w278335.1 y).1 (w278335.1 z).1, fun x u n =>
    let ⟨_, ⟨_, w747348⟩, w583709, w462446⟩ := (w278335.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, w915672⟩ := (w278335.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, w097526 w747348 c1⟩, mul_ne_zero w583709 c2, fun σ v => mul_eq_zero.2 (v.imp (w462446 σ) (w915672 σ))⟩⟩

variable (d : w194980 𝔥 a j w)
include d
theorem w625660 (h : v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨w222501 d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem w704191 (n : Λ.Normal) (h : w232148 𝔥 a j w Λ k f) (γ : G) : w232148 𝔥 a j w Λ k (v276258 a j k f γ) :=
  have b := w096790 d ⟨h.holo, h.w609506⟩ γ
  ⟨b.1, fun δ u τ t => by rw [w183191 d γ δ t, w600832 d h (n.conj_mem δ u γ) t], b.2⟩
theorem w233229 (n : Λ.Normal) (h : v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) W) (γ : G) :
    v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := w278335.1 h
  refine w278335.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ w222501 d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, w207706⟩ := h2 _ (w222501 d γ⁻¹ u) fun v => z ⟨_, v, w642744 d γ u⟩
  refine ⟨_, ⟨k, w704191 d n f1 γ⁻¹⟩, mt (w542096 d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [w542096 d _ (w222501 d γ (h1 v)), w570534 d γ (h1 v)]
  exact w207706 y v
theorem w769968 (n : Λ.Normal) (w379032 : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (w300491 g)) :
    v556251 (v232593 𝔥) (w382262 𝔥 a j w Γ) W ↔ v556251 (v232593 𝔥) (w382262 𝔥 a j w Λ) W ∧ v609327 a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.w609506⟩, t.2⟩,
    (w722763 d (w278335.1 h).1).2 (w625660 d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := w278335.1 h
  refine w278335.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, w207706⟩ := h2 p u z
  obtain ⟨F, ⟨w747348, w583709⟩, w462446⟩ := v207764 (𝒱 := {f | w232148 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, w207706⟩
    (fun f u f' v c => ⟨w964112 u.1 (zero_add k ▸ w097526 (w985584 c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨w704191 d n f1 c.out, fun x t => (w542096 d _ (h1 t)).2 (w207706 _ ((w722763 d h1).1 e _ hc x t))⟩,
        fun v => f2 (w642744 d c.out u ▸ (w542096 d _ (w222501 d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (w225675 g 𝔥 G a j w d Λ F ⟨k, w747348⟩).2 w379032 Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ w583709 x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine w462446 _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, w487337 d _ _ u, w747348.inv _ (inv_mem s.2) _ (w222501 d γ u), v2, mul_zero]
theorem w714120 (Γ : Subgroup G) : w703726 a Γ (v232593 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨w222501 d γ u, fun δ _ => w487337 d δ γ u⟩⟩
theorem v738330 (n : Λ.Normal) (w379032 : Λ.FiniteIndex) : v748001 a Λ (v232593 𝔥) (w382262 𝔥 a j w Λ) (w382262 𝔥 a j w ⊤) :=
  ⟨w714120 d ⊤, w379032, w654703, w298831, fun _ h => w233229 d n h, fun _ h => w625660 d h, w769968 d n w379032 le_top⟩
theorem w309285 (le : Λ ≤ Γ) (h : W ⊆ v232593 𝔥) : v609327 a Γ (v609327 a Λ W) = v609327 a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [w487337 d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem w927567 (le : Λ ≤ Γ) (S' : Set (w300491 g)) : w733592 𝔥 a Γ S' ↔ ∃ S, w733592 𝔥 a Λ S ∧ S' = v609327 a Γ S :=
  ⟨fun ⟨𝔨, w456038, w475049, e⟩ => ⟨_, ⟨𝔨, w456038, w475049, rfl⟩, e.trans (w309285 d le (Top.w339806 w456038)).symm⟩,
    fun ⟨_, ⟨𝔨, w456038, w475049, e⟩, e'⟩ => ⟨𝔨, w456038, w475049, by rw [e', e, w309285 d le (Top.w339806 w456038)]⟩⟩
theorem w890270 (dom : w390190) (n : Λ.Normal) (h : w733592 𝔥 a Λ W) (γ : G) : w733592 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, w456038, w475049, rfl⟩ := h
  obtain ⟨w395336, w747348, w583709⟩ := dom g 𝔥 G a j w d γ 𝔨 w456038
  have m := Top.w339806 w456038
  refine ⟨w395336, w747348, w583709 ▸ w475049.image _, w583709 ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← w487337 d _ _ (m u), ← w487337 d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← w487337 d _ _ (m u), ← w487337 d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end v805736.w446365
