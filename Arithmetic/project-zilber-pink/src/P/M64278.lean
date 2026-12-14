import P.M77265

set_option autoImplicit false

noncomputable section
namespace w581521.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure w816339 {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  w080042 : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def w283858 {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem v053814 {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace w816339
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : w816339 ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem v500975 : w263970 (w283858 ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => v053814 _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => w860166.2 fun s m => ?_,
    fun S a φ => v053814 _ fun s => v053814 _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, w860166.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ w680479 S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem w883369 (h : ∀ b, w283858 ρ (W b)) (s : w565168 W H) : w565168 W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.w080042,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem w648953 (F : w559729 W) (s : w565168 W (ρ φ₁ H)) (c : ℝ) : w283858 ρ (ev (ρ φ₁ H) c) := fun φ x m => w484307.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.v957260 s n (w484307.1 m)
  rw [← R.r2, w484307.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem v714870 [FiniteDimensional ℝ G] (F : w559729 W) (h : ∀ b, w283858 ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : w196953 e f) {l : Fin r → ℝ}
    (w702372 : ∀ i, 0 < l i) (w464246 : StrictAnti l) (s : w565168 W (w196953.v840495 e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, w397177 z (ev (w196953.v460018 e f t) 2)) ∧ w283858 ρ (ev (w196953.v460018 e f t) 2) := by
  have st : ∀ z ∈ W 0, w397177 z (ev (w196953.v460018 e f t) 2) := fun z => E.w006465 w702372 (fun i a j b => w464246 (up i a j b))
    (fun i => F.w457624 (F.w579066 s (E.w118848 l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.v957260 s n k
      exact_mod_cast (q 0).1 m
  have s' := R.w883369 h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.v343061 w702372 w464246 (R.v500975.map u h1) (fun c => by
    convert R.w648953 F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, w484307, w484307, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.w579066 s (lie_self _))) (st _ (F.w579066 s' (lie_self _))) ▸ this⟩
end w816339

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def w915273 (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => w553413 κ θ ⁅w169090 y N, u⁆ u, fun a b => by
  simp only [w169090, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [w169090, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem w826461 (h : N ∈ v458626 κ θ y w a) (h' : N' ∈ v458626 κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ v458626 κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ w915273 κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem w796084 {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ v458626 κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ v458626 κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ w915273 κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((w915273 κ θ y u).map_smul _ _).symm⟩
theorem w073410 (C : w111766 κ θ) (a0 : 0 ≤ a) (h : N ∈ v458626 κ θ y w a) : N ∈ v458626 κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.w374192 u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure v441415 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  w646030 : ∀ y ∈ X, w806778 κ (θ y) y (p y)
  w456816 : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅v674267 e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  w066701 : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  w648953 : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  w457624 : ∀ Z S, w397177 Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  w754151 : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace v441415
variable (M : v441415 κ θ ex X p T)
include M
theorem w122547 (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.w456816, map_add, map_smul, M.lie]
theorem w287573 (Z y u v : G) : w553413 κ (θ (ex Z y)) (ex Z u) (ex Z v) = w553413 κ (θ y) u v := by
  rw [w111766.w128473, w111766.w128473, M.w122547, M.iso]
theorem w720762 (v : G) : ex 0 v = v := by simpa using M.w648953 0 0 v (by simp)
theorem w428981 (st : ∀ b, w397177 Z (W b)) {b : ℤ} {x : G} (h : x ∈ w779923 W (θ y) b) : ex Z x ∈ w779923 W (θ (ex Z y)) b :=
  ⟨M.w457624 _ _ (st _) _ h.1, mem_comap.2 (M.w122547 Z y x ▸ M.w457624 _ _ (st _) _ h.2)⟩
end v441415

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem w129510 (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem w072647 {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (v458626 κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * w553413 κ θ u u ≤ w915273 κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem w772639 {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : w806778 κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ v458626 κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ v458626 κ θ y w 0 := by
  have : Continuous fun N' => 16 * (w553413 κ θ (N' - N) (N' - N) * w553413 κ θ y y) :=
    continuous_const.mul (((w129510 _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact w073410 P.tow111766 (half_pos c0).le (w825659 P c0 h m d)

namespace v441415
variable (M : v441415 κ θ ex X p T) (hy : y ∈ X) (w062698 : w279396 (θ y) y E w)
include M hy w062698
theorem v439092 (st : w397177 Z (ev w 2)) (h : N ∈ v458626 κ (θ y) y w 0) : ex Z N ∈ v458626 κ (θ y) y w 0 := by
  have P := M.w646030 y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.w457624 _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ v458626 κ (θ y) y w c → ex Z N ∈ v458626 κ (θ y) y w 0 := fun N c c0 h => by
    have w130284 : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ v458626 κ (θ y) y w 0} := ⟨w072647.preimage w130284, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := w062698.v668078 P ht fun u m => by
        obtain ⟨v, q⟩ := w062698.w403562 P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((w130284.tendsto t).eventually (w772639 P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.w720762] using w073410 P.tow111766 c0.le h⟩).ge (Set.mem_univ 1)
  have w130284 : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact w072647.mem_of_tendsto (b := 𝓝[>] 0) ((w130284.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (w826461 h (w062698.v791575 P) q.le))

theorem v392561 (F : w559729 W) (D : Dual κ W) (st : ∀ z ∈ W 0, w397177 z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ v458626 κ (θ y) y w 0,
    ∃ y', T N x y' ∧ w553413 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.w646030 y hy
  refine ⟨2 * w553413 κ (θ y) (y - θ y E) (y - θ y E) + 2 * w553413 κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => w451289 (M.w646030 y h) F D).2 (fun x => ∀ N ∈ v458626 κ (θ y) y w 0, ∃ y', T N x y' ∧
      w553413 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.v439092 hy w062698 (st _ (neg_mem m)) k)
    have := M.w754151 Z _ _ _ a
    rw [← M.w287573 Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, w855738, -, a1, a2, a3, -, -, w560602⟩ := w062698.split P le_rfl k
    refine ⟨_, a3 ▸ M.w066701 y hy r e t w855738 fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.w226964] at w560602
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at w560602 ⊢
    generalize y - θ y E = u
    have := P.w374192 (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end v441415

end w581521.N.A
