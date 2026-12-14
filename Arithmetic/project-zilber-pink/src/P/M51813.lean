import P.M30128
import P.M74099
import P.M04731
import P.M63722

set_option autoImplicit false
noncomputable section
namespace w837530.T
open MvPolynomial Filter Topology Set Function w581521 w581521.w234091.w544874 w175273 w175273.w892357 w175273.T w175273.M w399838.U
open w810138 (w478944 w300491)
open w810138.F (v556251 w357546 w003027 v343061)
open w228282 (co w982834 w419489 w521616)
open w175273.w323815 (w203803 w864450 w849590 w854379)

variable {g r j M M' : ℕ} {B : w892357 g} {B' : w892357 (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : w295602 B.D.n ℝ → κ → ℂ} {θ' : w295602 B'.D.n ℝ → κ' → ℂ}
abbrev w043532 (B : w892357 g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev w485854 (p : Fin j → B.P r) (c : Fin j → w228282.w247873 g r M × κ) : ℂ := ∏ i, w228768 (co M) θ (p i) (c i)
theorem w544813 {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : w478944 (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : w478944 (φ (p i)) (φ (q i)) :=
  have n' := w854379 h n
  w849590 (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (w300492 n' i t).symm.trans ((w228282.C.w909157 h c _).symm.trans (w300492 n i t)))
theorem w000407 : Continuous (w283160 (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => w399838.U.w283160 e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((w003572 j).comp u).prodMk v
variable (a : w481439) (x : w037870) (w857491 : w399838.U.w353565 e) (L : w779333 B r M θ) (L' : w779333 B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem w125775 : ∃ 𝒯, w810138.F.v827334 (w043532 B r j) (w485854 M θ) 𝒯 :=
  w542701.v452872 L.mod.choose_spec (Y := w043532 B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem w379645 (u : p ∈ w043532 B r j) (v : q ∈ w043532 B r j) : w478944 (w485854 M θ p) (w485854 M θ q) ↔ ∀ i, q i ∈ w059429 M {p i} := by
  refine ⟨fun h i => ?_, fun h => w542701.v477196 (u := fun i => w228768 (co M) θ (p i)) (v := fun i => w228768 (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((w125775 L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (w544813 n h i)
include a
include w857491 in
theorem v509008 : MapsTo (w283160 e) (w043532 B r j) (B'.X (r * j)) :=
  fun _ u => ⟨w228282.w018871.w419421 j _ fun i => (u i trivial).1, (w857491.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem v407895 {p q : B.P r} (u : p ∈ B.X r) : q ∈ w059429 M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact w430380 a x (w228282.w822929 a.l v) w u
include L in
theorem e2 (W) : w807418 e M W = w080424 (w043532 B r j) (w485854 M θ) (w283160 e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ w043532 B r j := fun i _ => v407895 a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (w379645 L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (w379645 L u o).1 v i⟩, w⟩⟩
include L in
theorem w749805 (u : p ∈ w043532 B r j) {c} (n : w485854 M θ p c ≠ 0) : ∃ K ⊆ w043532 B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (v343061 (w485854 M θ) c p),
    ∀ z ∈ w043532 B r j, w485854 M θ z c ≠ 0 → v343061 (w485854 M θ) c z = u → ∃ q ∈ K, w478944 (w485854 M θ q) (w485854 M θ z) := by
  obtain ⟨m0, w894543, ⟨_, _, w113447⟩, _, b⟩ := L.w499190
  have w841755 := a.b.w860498 g r M _ _ w113447
  choose K w456038 w475049 w303567 using fun i => w175273.w323815.w749805 x w841755 b m0 w894543 (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => w456038 i, isCompact_univ_pi w475049, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (w300492 n i))).eventually (w303567 i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q w087246 _ w105579 using fun i => w568053 a (w456038 i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (w300492 w i)).symm)
  exact ⟨q, fun i _ => w087246 i, (w379645 L (fun i _ => w456038 i (w087246 i)) v).2 w105579⟩
include w857491 L'
theorem v357555 {Z} (s : Z ⊆ w043532 B r j) : w059429 M' (w283160 e '' Z) = up (B'.X _) (w228768 (co M') θ') (w283160 e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ w059429 M' {w283160 e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := v509008 a w857491 (s m)
      ⟨v407895 a x t o, p, m, (L'.sep _ t _ (v407895 a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => w253176 (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (v509008 a w857491 (s m)) _ u).1 v)⟩
theorem v510590 (l1 : w436873) (w601501 : w554999) : v556251 (B'.X _) (w357546 (w228768 (co M') θ')) (up (B'.X _) (w228768 (co M') θ') (w283160 e) (w043532 B r j)) := by
  obtain ⟨-, w221899, ⟨k, hk⟩, -⟩ := w601501 g r j B B' e w857491
  refine w844588.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (w228768 (co M') θ') (w283160 e) (w043532 B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨v509008 a w857491 m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show v460018 k (w283160 e p) = w283160 e '' w043532 B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (w221899 q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ v509008 a w857491 s, q, y⟩⟩, v357555 a x w857491 L' subset_rfl] at this
  exact z ((w844588.1 this).2 w u n)
include L
theorem v675756 (w269440 : M ∣ M') (u : p ∈ w043532 B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ w043532 B r j, eval (w228768 (co M') θ' (w283160 e q)) Q = μ q * w485854 M θ q i := by
  have w128421 := w228282.w018871.w700908 a.b.hB1
  obtain ⟨-, w894543, -, _, b⟩ := L.w499190
  obtain ⟨m0', -, ⟨_, _, w726247⟩, _, b'⟩ := L'.w499190
  obtain ⟨ι, hι⟩ := (w128421 g r j M).2 M' m0' w269440
  choose μ n q hq using w812882 a w128421 m0' (dvd_trans (by norm_num) w726247.w441847.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (v509008 a w857491 u))
  obtain ⟨l, -, w338389⟩ := b.full
  obtain ⟨_ | l', w702372, w202373⟩ := b'.full
  · exact absurd w702372 (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (w283160 e t).2 i₂ ^ j * co M' (w283160 e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (v451400 x w894543 j _ e w857491).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (w338389 (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (w202373 l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (w912113 x.lv _ w269440 v)⟩
  obtain ⟨G, g1, g2⟩ := v758983 {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (v509008 a w857491 v).2, show F (w283160 e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (w283160 e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, w892357.w228768]; ring
theorem fin {W} (c : v556251 (B'.X _) (w357546 (w228768 (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, v556251 (B'.X _) (w357546 (w228768 (co M') θ')) Y ∧ w810138.F.dim (B'.X _) (w357546 (w228768 (co M') θ')) Y = w810138.F.dim (B'.X _) (w357546 (w228768 (co M') θ')) W) ∧
      ∀ q ∈ w043532 B r j, q ∈ w080424 (w043532 B r j) (w485854 M θ) (w283160 e) W ↔ w283160 e q ∈ ⋃₀ 𝒞 := by
  have w128421 := w228282.w018871.w700908 a.b.hB1
  have w894543 := L.w499190.2.1
  obtain ⟨m0', -, ⟨_, _, w726247⟩, _, b'⟩ := L'.w499190
  have mb' := a.b.w860498 _ (r * j) M' _ _ w726247
  have s := (w844588.1 c).1
  refine ⟨{Y | (∃ γ, w419489 γ ∧ ∃ δ ∈ B'.D.w499190 1, Y = v481252 γ δ '' W) ∧ ∀ q ∈ w043532 B r j, w283160 e q ∈ Y → q ∈ w080424 (w043532 B r j) (w485854 M θ) (w283160 e) W},
    (w931878 a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.w127998 _ _ _ _ (w061942 a x mb' b' u v)).2 W c
    rw [show v481252 γ δ '' W = w810138.F.w373349 (fun p z => p ∈ B'.X _ ∧ z = v481252 γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y w223984 y2 using (w379645 L v u).1 w
    have g2 := fun i => w228282.w822929 a.l (g1 i)
    obtain ⟨β, w747348, w583709⟩ := w000402 a w128421 j γ g2
    obtain ⟨η, h1, h2⟩ := (v451400 x w894543 j _ e w857491).2 δ d1
    have w921178 : ∀ t ∈ w043532 B r j, v481252 β η (w283160 e t) = w283160 e fun i => v481252 (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (w583709 _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, w747348, η, w912113 x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, w617143, w020316⟩ => ?_⟩, _, m,
      (w921178 p v).trans (congrArg _ (funext fun i => by rw [y2 i, w223984 i]; rfl))⟩
    have o' : (fun i => v481252 (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ w043532 B r j := fun i _ => w430380 a x (w228282.w208700 a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', w203803 ((w379645 L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← w764554 a w747348 η (v509008 a w857491 o'), w921178 _ o', show (fun i => v481252 (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using w764554 a (w228282.w208700 a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← w020316, w764554 a w747348 η (s w617143)]
    exact w617143
theorem w321856 (l1 : w436873) (w601501 : w554999) (w269440 : M ∣ M') : w775528 (w043532 B r j) (B'.X _) (w485854 M θ) (w228768 (co M') θ') (w283160 e) :=
  ⟨w125775 L, L'.mod, v509008 a w857491, v510590 a x w857491 L' l1 w601501, fun _ => v675756 a x w857491 L L' w269440, fun _ => fin a x w857491 L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (w175273.w323815.w412949 a x L.w499190.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (w175273.w323815.w412949 a x L'.w499190.2.2.2.choose_spec c).comp w000407.continuousOn (v509008 a w857491)⟩, fun _ u _ => w749805 a x L u⟩
omit w857491 L L'
theorem w737314 (l1 : w436873) (w601501 : w554999) : w329198 := by
  intro g r j B B' e w857491 M M' κ κ' _ _ θ θ' w269440 L L'
  have h := w321856 a x w857491 L L' l1 w601501 w269440
  have w807418 : v699124 := fun _ _ _ _ => Z.A.w309456
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [v357555 a x w857491 L' (w844588.1 c).1]
    exact h.w190987 c
  · rw [v357555 a x w857491 L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.w300553 a.G w807418 o s, h.w104384 a.G w807418 o s⟩
end w837530.T
