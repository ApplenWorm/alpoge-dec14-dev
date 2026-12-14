import P.M42255
import P.M96737
import P.M60058
import P.M41213
import P.M38006

set_option autoImplicit false
noncomputable section
namespace w837530.T
open MvPolynomial Filter Topology Set Function w581521 w581521.w234091.w544874 w175273 w175273.w892357 w175273.T w175273.M w399838.U
open w810138 (w478944 w300491)
open w810138.F (v556251 w357546 w003027 v343061)
open w228282 (co w982834 w419489 w521616)
open w175273.w323815 (w203803 w864450 w849590 w854379)
variable {g r j M : ℕ}

theorem v451400 (x : w037870) {D : w063846} (w894543 : 3 ∣ M) (j : ℕ) : ∀ (E : w063846) (e : Fin j × Fin D.n ≃ Fin E.n), w542701.w353565 e →
    (∀ w (f : Fin j → w295602 D.n ℝ → ℂ), (∀ i, D.w387038 M w (f i)) → ∃ F, E.w387038 M w F ∧ ∀ p, F (w542701.w283160 e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → w473129 D.n, (∀ i, δ i ∈ D.w499190 M) → ∃ η ∈ E.w499190 M, ∀ p, v089970 η (w542701.w283160 e p) = w542701.w283160 e fun i => v089970 (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(w964983.P.w902096 E).one_mem, fun γ _ y _ => by simp [w063846.w825404]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := w542701.w857491 D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.w938532.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((w542701.v015092 e).trans e') (.inl i))) * F fun i => z (((w542701.v015092 e).trans e') (.inr i)),
        ⟨w964983.P.w887782 ((w964983.P.w902096 E').mul_mem (w397338 h x.ch (u 0).1) (w971959 h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (w005403 h x.lv w894543 γ).1 k
        obtain ⟨y, y', rfl⟩ := w133794 ((w542701.v015092 e).trans e') z
        obtain ⟨c, c'⟩ := (w719340 h y y').1 m
        beta_reduce
        rw [w055416, w243096, w878830, w243096, w878830, w957479, w649772 h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [w542701.w650165 e, w243096, w878830, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (w005403 h x.lv w894543 _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [w542701.w650165 e, w542701.w650165 e, w055416, q]; rfl⟩

theorem w003572 : ∀ j, Continuous (w228282.w018871.w283160 (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((w003572 j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (w228282.w573246 _ _ g r) (w228282.w573246 _ _ g r)
theorem w419421 (w128421 : w228282.w018871.w384032) (j) (T : Fin j → w300491 (g + r)) (h : ∀ i, T i ∈ w982834 g r) : w228282.w018871.w283160 j T ∈ w982834 (g * j) (r * j) :=
  ((w128421 g r j 0).1.choose_spec T h).1
variable (a : w481439) (w128421 : w228282.w018871.w384032)
include a
include w128421 in
theorem w000402 : ∀ j (γ : Fin j → w810138.w467740 (g + r)), (∀ i, w419489 (γ i)) → ∃ β : w810138.w467740 (g * j + r * j), w419489 β ∧
    ∀ T, (∀ i, T i ∈ w982834 g r) → w810138.v089970 β.1 (w228282.w018871.w283160 j T) = w228282.w018871.w283160 j fun i => w810138.v089970 (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := w000402 j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.w055765 (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (w419421 w128421 j _ fun _ => m _) _ (m _)).trans (congrArg (w228282.w228578 · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (w066881 : 2 ∣ M)
include m0 w066881
theorem w693858 {T : w300491 (g + r)} (m : T ∈ w982834 g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.w450594 g M m0 w066881 (w228282.v918804 T) m.2).1 ((w228282.w340883 T).mulVec fun j => w228282.v821038 none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, w810138.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include w128421 in
theorem w812882 : ∀ j (T₀ : Fin j → w300491 (g + r)), (∀ i, T₀ i ∈ w982834 g r) → ∀ i, ∃ μ : (Fin j → w300491 (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ w982834 g r) → co M (w228282.w018871.w283160 j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → w300491 (g + r), (∀ i, T i ∈ w982834 g r) → ∀ k, co M (w228282.w018871.w283160 (j + 1) T) k =
      co M (w228282.w018871.w283160 j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (w419421 w128421 j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := w693858 a m0 w066881 (w419421 w128421 j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (w228282.w018871.w283160 j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := w693858 a m0 w066881 (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := w812882 j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit w066881

variable (x : w037870) {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (w810138.w529675 g M))}
  (w841755 : w521616 g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem w430380 {N γ δ} (u : w419489 γ) (v : δ ∈ B.D.w499190 N) {p} (h : p ∈ B.X r) : v481252 γ δ p ∈ B.X r :=
  ⟨w228282.w893910 a.G a.l u h.1, v568754.w893910 x.lv v h.2⟩
include w841755 b
omit m0 in
theorem w061942 {γ δ} (u : w419489 γ) (v : δ ∈ B.D.w499190 1) : w003027 (B.X r) (w357546 (w892357.w228768 (co M) θ)) fun p z => p ∈ B.X r ∧ z = v481252 γ δ p := by
  have fwd : ∀ {γ δ}, w419489 γ → δ ∈ B.D.w499190 1 → ∀ f ∈ w357546 (w892357.w228768 (co M) θ), ∃ f' ∈ w357546 (w892357.w228768 (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (v481252 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := w841755.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := v957874 x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : w478944 (co M p.1) fun i => (ζ i)⁻¹ * co M (w810138.v089970 γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => w228282.C.w875545 w841755 (w228282.w893910 a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (w248185 hP (w390009 h (g2 _ w.2))).symm.trans (Eq.congr_left ((w228282.w979088 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, w504903, mul_assoc]
    exact congrArg _ ((w660582 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := w228282.w208700 a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ w430380 a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, w430380 a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (w764554 a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (w430380 a x u v h.1), w764554 a u δ h.1]⟩⟩
theorem w931878 {W : Set (B.P r)} (c : v556251 (B.X r) (w357546 (w892357.w228768 (co M) θ)) W) :
    {Y | ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 1, Y = v481252 γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := w841755.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (w844588.1 c).1
  have k : ∀ {γ γ' δ δ'}, w419489 γ' → γ'⁻¹ * γ ∈ w228282.w457624 g r M → δ'⁻¹ * δ ∈ B.D.w499190 M → v481252 γ δ '' W ⊆ v481252 γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := w430380 a x (w228282.w822929 a.l v) w (s m)
    exact ⟨_, w576349 c m o ((w175273.w323815.v709014 w841755 b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← w873907 a (w228282.w822929 a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.w499190 1 ⧸ (B.D.w499190 M).subgroupOf (B.D.w499190 1)))).image
    fun t => v481252 t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.w499190 M).subgroupOf (B.D.w499190 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have w247127 := QuotientGroup.eq.1 w'
  have w187560 := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) w187560).antisymm (k u' w w247127)⟩

omit m0 w841755 b
omit a x in
theorem w300492 {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    v343061 (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = v343061 φ (c i) (p i) t := by
  have := w542701.w215508 (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [v343061, w542701.w215508 fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end w837530.T
