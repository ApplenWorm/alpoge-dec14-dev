import P.M75138
import P.M23627
import P.M57893
import P.M93129

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v568754
open Matrix Complex Set Filter Topology w174642.B w174642.w370419
open w581521.w964983 (v930430 w488775)
open v805736.w446365 (w844588 v874007 w152397)
open Metric MvPolynomial
variable {D : w063846} {Λ Γ : Subgroup (w473129 D.n)}

def w568236 (D : w063846) (G : Subgroup (w473129 D.n)) (U : w508236 D.n) (S : Set (w295602 D.n ℝ)) : Prop := ∃ y, D.w496948 U y ∧ S = w059429 G (D.v460018 U y)
theorem w090618 (lv : F.w249175) (w599009 : F.w997614) {γ} (g : γ ∈ D.w499190 1) {U y} (h : D.w496948 U y) :
    D.w496948 (U.map (w430843 γ).mulVecLin) (v089970 γ y) ∧ v089970 γ '' D.v460018 U y = D.v460018 (U.map (w430843 γ).mulVecLin) (v089970 γ y) := by
  obtain ⟨a, b, -⟩ := w599009 D D _ U y ((lv D 1).2 γ (v905798 lv g)) h
  rw [show w343542 (w430843 γ) = w656176 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem w898133 {U y x} (h : x ∈ D.v460018 U y) : D.v460018 U x = D.v460018 U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (w398963 U).add_mem_iff_left h.2]
theorem w184120 (le : Λ ≤ Γ) (U S') : w568236 D Γ U S' ↔ ∃ S, w568236 D Λ U S ∧ S' = w810138.F.v609327 (fun γ : Γ => v089970 γ.1) ⊤ S := by
  simp only [w415444]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (w573963 le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (w573963 le _)⟩⟩

theorem w380345 (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} (K : w032377 D θ Γ Λ) :
    w810138.F.w755641 D.X (w296653 D Λ) fun S => ∃ U, w568236 D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, w568236 D Λ U S) → w810138.F.w989219 D.X (w296653 D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, w568236 D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨v929462 D, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩, rfl⟩,
      fun x v => w828154 _ _ ⟨(w844588.1 w.1).1 v, L.w889875⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.v460018 U y ∩ v089970 γ '' D.v460018 U' y').Nonempty},
      ∃ V, w568236 D Λ V (w059429 Λ (D.v460018 U y ∩ v089970 γ '' D.v460018 U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := w090618 lv w599009 (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.w733777 ((w497427 D U y u).1 x a).1 ((w497427 D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← w898133 a, ← w898133 b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.w442435.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.w442435.le v.2).1⟩, v.1, (L.w442435.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => w059429 Λ (D.v460018 U y ∩ v089970 γ '' D.v460018 U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.v460018 U y ∩ v089970 (α⁻¹ * β) '' D.v460018 U' y' := ⟨hp, q, hq, by rw [w963817, ← e, w303234]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (w963817 _ _ x).symm⟩
theorem w329186 (fr : w640954) {y : ℂ → w295602 D.n ℝ} {F : ℂ → w196953 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, w012146 D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, w464246, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((w464246 _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem w209553 (hc : Lie.w725101) (w039537 : G.w016293) {y : ℂ → w295602 D.n ℝ} {F : ℂ → w196953 D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, w012146 D.L D.y₀ (y t) (F t)) (w207706 : D.w676963 y) {a : ℕ}
    (tr : w944042 a fun t (p : Fin D.n × Fin (w293545 D.L D.y₀)) => F t p.1 p.2) : w810138.w890648 a fun t => D.co D.y₀ (y t) := by
  refine w039537 D y (fun t => of fun p q => if h : q.1 < w293545 D.L D.y₀ then F t p ⟨q, h⟩ else 0) a w207706 (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [w810138.w536605, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.v132842 (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, w577540, ← w307075, w174642.w942788.w051792 (D := w174642.w942788.w871141 _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : w293545 D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : w427199 D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (w852472 (w865828 hc (f2 t u).1) (v749107 (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < w293545 D.L D.y₀
    · simpa only [w810138.w536605, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem w133875 (n1 : w810138.F.w966260) (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (hc : Lie.w725101) (fr : w640954) (ch : w832119) (as : w468798)
    (w039537 : G.w016293) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : w032377 D θ Γ Λ)
    (w087246 : w810138.F.w937705 D.X (w296653 D Γ)) (w862949 : ∀ U y, D.w496948 U y → w810138.F.v556251 D.X (w296653 D Γ) (w059429 Γ (D.v460018 U y)))
    (d3 : ∀ Z, w810138.F.w989219 D.X (w296653 D Λ) Z →
      w810138.F.dim D.X (w296653 D Γ) (w059429 Γ Z) = w810138.F.dim D.X (w810138.F.w357546 θ) (w059429 (D.w499190 3) Z))
    (w485701 : ∀ U y, D.w496948 U y → w810138.F.dim D.X (w296653 D Γ) (w059429 Γ (D.v460018 U y)) = D.w457948 U y)
    (y : ℂ → w295602 D.n ℝ) (F : ℂ → w196953 D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, w012146 D.L D.y₀ (y t) (F t)) (w207706 : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, w568236 D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, w810138.F.w989219 D.X (w296653 D Γ) V → y '' ball 0 1 ⊆ V →
      w944042 a (fun t (p : Fin D.n × Fin (w293545 D.L D.y₀)) => F t p.1 p.2) →
        w810138.F.dim D.X (w296653 D Γ) S < a + w810138.F.dim D.X (w296653 D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := w329186 fr f1 f2
  have a0 := fun a => w209553 hc w039537 f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, w207706⟩ (a := a)
  obtain ⟨t₀, h₀, w207706⟩ := w207706
  obtain ⟨-, -, -, -, ψ, -, w915672⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.w750543 f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, w873201, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.w499379 c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg w873201.le]
    exact mul_lt_of_lt_one_right w873201 (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.w750543 f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 w873201) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 w873201.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg w873201.le, div_lt_one w873201]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, w780697, w991243⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => w207706 ((w915672 _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (w915672 _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, w747348, w583709⟩ := (w844588.1 (w862949 U _ u1)).2 _ (f2 t u).1 z
    exact w747348 (ext f p (fun s w => w583709 _ (w828154 _ _ (w780697 s w))) t u)
  refine (w485701 U _ u1).trans_lt (w991243 a (w810138.F.dim D.X (w296653 D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ w810138.F.w357546 θ, D.w750543 f := fun f ⟨_, P, _, _, e⟩ => e ▸ (w271985 B.w499379 P).1
  have z := (w475049 _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have w617143 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ w810138.F.w357546 θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, w020316, w209388, w574720⟩ := v805736.w446365.w005625 c.cl n1 n c.act c.w590779 z v1 fun x u => by_contra fun w =>
    let ⟨f, w747348, w583709, w462446⟩ := (w844588.1 (c.v609327 v1)).2 x u.1 w
    w583709 (u.2 f w747348 fun p t => w462446 p ((w415444 _ V).ge (w828154 _ _ (l t))))
  rw [← w574720, w415444] at z w617143
  exact (rel w456038 w475049 w595371 B.model z ⟨_, w617143 0 o, hc₀⟩ ((d3 Z w020316).ge.trans ((n1 _ _ _ w087246).2.2.2.1 _ _
    ((w415444 Γ Z).ge.trans ((v805736.w446365.w081381 w209388).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (w617143 _ (m t s).2) (m t s).1⟩

theorem v651521 (n1 : w810138.F.w966260) (w705934 : w810138.F.w537396) (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (p2 : w810138.F.w260135) (hc : Lie.w725101)
    (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (fr : w640954) (ch : w832119) (w899098 : w950072) (ho : w444342) (w603763 : w812411) (w357546 : w846000) (sp : w865545)
    (snd : w006228 → w849985) : G.w894110 := fun w925231 as al w959335 w039537 _ ge => by
  suffices h : ∀ (D : w063846) Γ, v724242 D.L D.y₀ Γ → w413564 D.L D.y₀ Γ ∧ w851888 D.L D.y₀ Γ ∧ w940044 D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd w925231 n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := w925231 D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := w537204 n1 w595371 p2 lv w959335 w899098 ho w603763 w357546 sp B ar
  have w624511 := w380345 lv w497427 w599009 K
  have w273546 := w133875 n1 w456038 w475049 w595371 hc fr ch as w039537 B K
  obtain ⟨g1, w166225, le, w414664, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.w499190 1 → ∀ U (γ : G), ∃ U', ∀ S, w568236 D Λ U S → w568236 D Λ U' (v089970 γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (w090618 lv w599009 (a γ.2) u).1, by rw [e, w992061 nm (a γ.2), (w090618 lv w599009 (a γ.2) u).2]⟩⟩
  obtain ⟨w087246, -, -, w862949, -⟩ := w705934 _ _ (fun γ : Γ => v089970 γ.1) ⊤ D.X (w296653 D Λ) (w296653 D Γ) (fun S => ∃ U, w568236 D Λ U S)
    (fun S => ∃ U, w568236 D Γ U S) n c'.act c'.w590779 c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((w184120 le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (w184120 le U S').2 ⟨S, h, e⟩⟩⟩) w624511
  have d3 : ∀ Z, w810138.F.w989219 D.X (w296653 D Λ) Z →
      w810138.F.dim D.X (w296653 D Γ) (w059429 Γ Z) = w810138.F.dim D.X (w810138.F.w357546 θ) (w059429 (D.w499190 3) Z) := fun Z z => by
    rw [← w415444, ← w415444, w152397 c.cl n1 n c.act c.w590779 z, w152397 c'.cl n1 n c'.act c'.w590779 z]
  have w485701 : ∀ U y, D.w496948 U y → w810138.F.dim D.X (w296653 D Γ) (w059429 Γ (D.v460018 U y)) = D.w457948 U y := fun U y u => by
    rw [← w573963 le, d3 _ (sp U y u), w573963 w414664, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have w384715 : v117186 D.L D.y₀ Γ = fun U y => w059429 Γ (D.v460018 U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.w063360 n1 n (t1 g1) (w184120 le) w624511 (c.w435874 n1 n (t1 w166225) (w184120 w414664) w624511 fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold w413564 w851888 w940044 w598899 w773262 w634093 dim v043199 w989219
  rw [e, w384715]
  exact ⟨⟨fun U y u => ⟨w862949.1 _ ⟨U, y, u, rfl⟩, w485701 U y u⟩, w862949.2⟩, w273546 w087246 (fun U y u => (w862949.1 _ ⟨U, y, u, rfl⟩).1) d3 w485701, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end w581521.v568754
