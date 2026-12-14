import P.M12816
import P.M57893

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v568754
open Matrix Complex Set Filter Topology w174642.B w174642.w370419
open w581521.w964983 (v930430 w488775)
open v805736.w446365 (w844588 v748001)
variable {D : w063846} {Λ Γ : Subgroup (w473129 D.n)} {W : Set (w295602 D.n ℝ)}

theorem w828154 {n : ℕ} (Γ : Subgroup (w473129 n)) (W : Set (w295602 n ℝ)) : W ⊆ w059429 Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (v834731 x).symm⟩
theorem w573963 (le : Λ ≤ Γ) (W : Set (w295602 D.n ℝ)) : w059429 Γ (w059429 Λ W) = w059429 Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [w963817, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, w828154 _ _ w, e⟩

theorem w573453 : w093633 := fun lv w924829 nu w603763 cn D M κ _ θ 𝒯 m0 w894543 B Λ U y f N => by
  have le : Λ ≤ D.w499190 1 := fun _ u => w648609 lv (v905798 lv (f.1 u))
  obtain ⟨s, c, sp⟩ := w603763 D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨w844588.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ w893910 lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    w573963 le_rfl _⟩, ⟨y, w828154 _ _ (w529582 N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, w731638⟩ := sp q hq ((range fun a : D.w499190 M ⧸ Λ.subgroupOf (D.w499190 M) => v089970 a.out⁻¹.1 q) ∩
      {t | q ∉ w059429 Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ w893910 lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have w204465 := (w457948 D).pow_mem (s g1) k
    obtain ⟨r, w575353, x, hx, e⟩ := cn D M κ θ 𝒯 m0 w894543 B k j Λ U y _ w204465 w f (w540123 l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, w271985
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.w499379 fun _ => w204465) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.w833129 ⟨γ, a⟩ v.1), t, v,
          e ▸ w665838 w f.1 (w540123 l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.w344779 q hq)
    have w969539 : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, w575353, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.w499190 M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.w833129 ⟨_, i⟩ hx.1)) w969539 ((l _ i x hx.1).symm.trans (w731638 _ ⟨⟨(⟨γ, a⟩ : D.w499190 M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (w963817 _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, w963817, w303234]
  · have k : ∀ Y, w810138.F.v556251 D.X (w296653 D Λ) Y → ¬ w059429 Λ (D.v460018 U y) ⊆ Y → ∃ f, D.w750543 f ∧
        (∃ x ∈ D.v460018 U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, w207706⟩ := (w844588.1 a).2 x t.1 fun b => n (w341202.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, w207706⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, w207706⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', w611070, ⟨x', t', w189500⟩, w043475⟩ := k Z z' fun c => n (.inr c)
    exact ((w924829 D U y N).2.2.2.2.2.2.2.1 f f' f1 w611070 fun x v => mul_eq_zero.2
      ((u (w828154 _ _ v)).imp (w207706 _) (w043475 _))).elim (fun v => f2 (v x t)) fun v => w189500 (v x' t')

theorem w934931 {a b : ℕ} {U : w508236 a} {V : Submodule ℝ (w295602 b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ w729349 x ∈ V)
    {y} (u : y ∈ w398963 U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem w405687 {U y} (h : D.w668408 U y) : D.w496948 U y ∧ v232593 D.L D.y₀ U = D.v460018 U y :=
  ⟨L.w115923 h, Set.ext fun _ => and_congr_right fun _ => ((w398963 U).sub_mem_iff_left h.2.2).symm⟩
theorem w459572 (lv : F.w249175) {γ} (g : γ ∈ D.w499190 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ v089970 γ '' v232593 D.L D.y₀ U = v232593 D.L D.y₀ U' := by
  have e : w343542 (w656176 ℚ γ) = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ w398963 (U.map (w656176 ℚ γ).mulVecLin) ↔ ∃ y ∈ w398963 U, v089970 γ y = x := fun x => by
    rw [L.w211200, e]
    rfl
  refine ⟨U.map (w656176 ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨w893910 lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, w787498 (v905798 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (w303234 γ y)).mp (w893910 lv (inv_mem g) u.1), v⟩, rfl⟩
theorem w992061 {γ} (n : ∀ γ ∈ D.w499190 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.w499190 1) (W : Set (w295602 D.n ℝ)) :
    v089970 γ '' w059429 Λ W = w059429 Λ (v089970 γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [w963817, w963817, w303234]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [w963817, w963817, inv_inv]; exact w303234 γ⁻¹ _⟩)
theorem w927567 (le : Λ ≤ Γ) (S : Set (w295602 D.n ℝ)) : w733592 D.L D.y₀ Γ S ↔ ∃ S', w733592 D.L D.y₀ Λ S' ∧ S = w059429 Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (w573963 le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (w573963 le _)⟩⟩

theorem w415444 (G : Subgroup (w473129 D.n)) (W : Set (w295602 D.n ℝ)) : w810138.F.v609327 (fun γ : G => v089970 γ.1) ⊤ W = w059429 G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure w032377 (D : w063846) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (w473129 D.n)) : Prop where
  g1 : Γ ≤ D.w499190 1
  w166225 : D.w499190 3 ≤ D.w499190 1
  le : Λ ≤ Γ
  w414664 : Λ ≤ D.w499190 3
  nm : ∀ γ ∈ D.w499190 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : v748001 (fun γ : D.w499190 3 => v089970 γ.1) (Λ.subgroupOf _) D.X (w296653 D Λ) (w810138.F.w357546 θ)
  c' : v748001 (fun γ : Γ => v089970 γ.1) (Λ.subgroupOf _) D.X (w296653 D Λ) (w296653 D Γ)
  n0 : w810138.F.w937705 D.X (w810138.F.w357546 θ)
  n : w810138.F.w937705 D.X (w296653 D Λ)
  gen : v805736.w446365.v893965 D.X (w296653 D Λ)
  sp : ∀ U y, D.w496948 U y → w810138.F.w989219 D.X (w296653 D Λ) (w059429 Λ (D.v460018 U y))
  e : v556251 D.L D.y₀ Γ = w810138.F.v556251 D.X (w296653 D Γ)
theorem w537204 (n1 : w810138.F.w966260) (w595371 : w810138.F.w738794) (p2 : w810138.F.w260135) (lv : F.w249175) (w959335 : w288750) (w899098 : w950072) (ho : w444342) (w603763 : w812411) (w357546 : w846000)
    (sp : w865545) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : v724242 D.L D.y₀ Γ) :
    ∃ Λ, w032377 D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, w207706, nm⟩ := (w899098 D).2 Γ ar
  have w166225 := ((w899098 D).1 3 three_pos).1
  have cl := (w603763 D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, w810138.F.v556251 D.X D.w414667 W ∧ w059429 G W = W ↔
      w810138.F.v556251 D.X (w296653 D Λ) W ∧ w810138.F.v609327 (fun γ : G => v089970 γ.1) ⊤ W = W := fun {G} l W => by
    rw [w415444]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (w341202.2 fun γ u => w341202.1 e γ (l u)))).symm
  have w321856 : ∀ {G 𝓕}, G ≤ D.w499190 1 → Λ ≤ G → (∀ W, w810138.F.v556251 D.X 𝓕 W ↔ w810138.F.v556251 D.X D.w414667 W ∧ w059429 G W = W) →
      v748001 (fun γ : G => v089970 γ.1) (Λ.subgroupOf G) D.X (w296653 D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨v834731 x, fun γ _ => ⟨w893910 lv (a γ.2) u, fun δ _ => w963817 _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      w844588.2 ⟨empty_subset _, fun _ _ _ => ⟨_, w820943 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      w844588.2 ⟨union_subset (w844588.1 y).1 (w844588.1 z).1, fun x u n =>
        let ⟨_, w747348, w583709, w462446⟩ := (w844588.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, w915672⟩ := (w844588.1 z).2 x u fun v => n (.inr v)
        ⟨_, w583675 w747348 c1, mul_ne_zero w583709 c2, fun σ v => mul_eq_zero.2 (v.imp (w462446 σ) (w915672 σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := w844588.1 ((cl W).1 h).1
      refine (cl _).2 ⟨w844588.2 ⟨forall_mem_image.2 fun x u => w893910 lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (w992061 nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, w747348, w583709, w462446⟩ := h2 _ (w893910 lv (a γ⁻¹.2) u) fun v => n ⟨_, v, w303234 γ.1⁻¹ x⟩
      exact ⟨_, w112835 ho (v905798 lv (a γ⁻¹.2)) w747348, w583709, forall_mem_image.2 fun y v =>
        (congrArg f (w303234 γ.1 y)).trans (w462446 y v)⟩,
      fun W h s u => w341202.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := w321856 w166225 w207706.1 (w959335 D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (w595371 _ _ _ θ 𝒯 B.model).1
  have n := c.w318652 n0.wf n0.bdd
  exact ⟨Λ, g1, w166225, le, w207706.1, nm, c, w321856 g1 le (w603763 D Γ g1).2.1, n0, n, c.gen n1 n (v805736.w446365.w786290 p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y w207706, funext fun W => propext (w357546 D Γ g1 W)⟩

theorem v512875 : w017304 := fun n1 w570428 w705934 w595371 p2 lv w924829 _ al w959335 w899098 ho w603763 w357546 sp => by
  suffices h : ∀ (D : w063846) r (θ : w295602 D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → v724242 D.L D.y₀ Γ → v006856 D.L D.y₀ Γ ∧
      (w810138.F.w485932 D.X (w810138.F.w357546 θ) D.w060384 → (∀ V, w989219 D.L D.y₀ Γ V → {W | w061664 D.L D.y₀ Γ V W}.Finite) ∧
        w912452 D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, w166225, le, w414664, nm, c, c', n0, n, gen, sp, e⟩ := w537204 n1 w595371 p2 lv w959335 w899098 ho w603763 w357546 sp B ar
  have mv : ∀ S, w733592 D.L D.y₀ Λ S → ∀ γ ∈ D.w499190 1, w733592 D.L D.y₀ Λ (v089970 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := w459572 lv g a
    exact ⟨U', a', e ▸ b.image _, (w992061 nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.w496948 ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show w729349 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (w508236 D.n) := Function.Surjective.countable
    (f := fun s : Finset (w295602 D.n ℚ) => Submodule.span ℚ (s : Set (w295602 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have w624511 : w810138.F.w755641 D.X (w296653 D Λ) (w733592 D.L D.y₀ Λ) := v805736.w446365.v540313 gen
    ((countable_range fun U => w059429 Λ (v232593 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨w456038, w475049⟩ := w405687 ⟨b.1, a, b.2⟩
      rw [w475049]
      exact sp U x w456038) fun p u => by
      obtain ⟨-, a, b⟩ := (w924829 D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨w059429 Λ (v232593 D.L D.y₀ (D.v804134 p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, w828154 _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := w459572 lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.v804134 p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (w963817 _ _ z).symm⟩
  obtain ⟨w087246, w105579, w358612, w862949, w343697⟩ := w705934 _ _ (fun γ : Γ => v089970 γ.1) ⊤ D.X (w296653 D Λ) (w296653 D Γ) _ (w733592 D.L D.y₀ Γ) n c'.act c'.w590779
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [w415444] using w927567 le S) w624511
  have op := fun o => w343697 (c.opt n1 n (fun S h γ _ => mv S h _ (w166225 γ.2)) (fun S => by simpa only [w415444] using w927567 w414664 S) w624511 o)
  unfold v006856 w912452 w018698 w061664 w316019 dim v043199 w989219
  rw [e]
  refine ⟨⟨fun y u => ?_, w862949.1, ?_, w862949.2⟩, fun o => ⟨op o, w570428 _ _ _ _ w087246 w862949 (op o)⟩⟩
  · have := w105579 _ (sp ⊥ y (nb y u))
    rw [w415444, w573963 le, show w059429 Γ (D.v460018 ⊥ y) = {x | ∃ γ ∈ Γ, x = v089970 γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (w934931 (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, w529582 (nb y u), w⟩⟩] at this
    exact this
  · have t : w398963 (⊤ : w508236 D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [w729349, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨v929462 D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.v460018 ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      w341202.2 fun γ g x => w893910 lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, w063846.w457948, t, top_inf_eq, v805736.w446365.w221617 c.cl n1 n c.act c.w590779 (v805736.w446365.w212374 c.act subset_rfl), ← w358612] at this
    exact this

end w581521.v568754
