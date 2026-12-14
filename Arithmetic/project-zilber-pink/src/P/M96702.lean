import P.M15267
import P.M87340
import P.M77392

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace w399838.w561525.w337339
open w581521 w399838.K Matrix MvPolynomial
open w926680.J (w182496 w441847)
variable {D : w063846} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : w581521.F.w249175) (w925231 : w006228) (it : v568754.w299484) (ho : v568754.w444342)

theorem v191352 (g : w265480 F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((w599283 (by omega) B).trans (g.le B))
theorem w899098 (g : w265480 F) (s : w224615 D B) (m : v080436 M B) : M ^ D.n ^ 2 ≤ F B :=
  have : w219439 (w407511 s.1) M 0 := ⟨m.2.2⟩
  have : w219439 (w407511 s.1) D.n 0 := ⟨s.2.1.1⟩
  v191352 g (w294069 s.1 _)
include lv
theorem w345994 (g : w265480 F) (q : w161096 F D R) (b : R ≤ B) (m : v080436 M B) (l : k ≤ F B) {u} (h : D.w387038 M k u) :
    (∀ y, w145145 D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.w345994 (F B) (b.trans (w963061 g B)) _ k l u (w157467 (w441847 lv m.1) (w899098 g (w892406 q.sd b) m)) (w182496 h)
include w925231 it ho
theorem w537612 {η : w295602 D.n ℝ → Fin r → ℂ} {f : w295602 D.n ℝ → κ → ℂ} {𝒞 : w295602 D.n ℝ → Prop} (p : 0 < M) (z : w524132 Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : v568754.w654877 D M η w) (m : ∀ i, D.w387038 M (w * j) (f · i)) (d : w806956 D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.w387038 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ w119390 Z (η y) ∧ w119390 Z (f y)) : w309431 D (w123946 (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨v568754.w605324 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ w118748 σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ w416359 w565506 using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P w047994 w260135 using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : w219439 (w407511 z) r 0 := ⟨l.1⟩
  have : w219439 (w407511 z) j 0 := ⟨l.2.1⟩
  have : w219439 (w407511 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, w779472 ℂ (w407511 z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, w779472 ℂ (w407511 z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact w565506 y i⟩
  have w685942 : w671894 (A 1 Z) fun c : Unit × (κ → w463224 (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : w463224 (Fin r) j // Finsupp.weight 1 (w097175 μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (w855738 (c.2 i)) * u y i' = eval (x y) (w855738 (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (w855738 (c.2 i₀)) ≠ 0 := w078961 z
  have cc : v811181 ℂ (κ → w463224 (Fin r) j → ℂ) ≤ A 1 Z := w294069 z _
  have e0 : ∀ y i, eval (x y) (w855738 fun μ : w463224 (Fin r) j => (P i).coeff (w097175 μ)) = σ y ^ j * f y i := fun y i => by
    rw [w063568 (w047994 i).totalDegree_le, hx, hom (w047994 i), ← w260135 i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, w915672⟩, w905775⟩ := (v783589.w180934 Unit _ (A 1 Z) ((w975141 z).w774495 1) (Nat.zero_le _) cc _ w685942 () () (fun i μ => (P i).coeff (w097175 μ))
    ⟨fun i μ => by_contra fun n => μ.2 (w047994 i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (w118748 _)) n₀)⟩).1
  rw [w541192] at w905775
  have al : w436018 ℂ (A 1 (A 3 Z)) c := v783589.w761550.1 Unit _ _ ((w975141 z).w774495 3) (Nat.zero_le _) (cc.trans (w599283 (by omega) Z)) _ _ (·.elim) w905775
  rw [w541192] at al
  have hm : ∀ i, (w855738 (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range w097175 := by_contra fun q => n (w137568 _ q)
    exact by_contra fun q => n ((w873893 _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (w855738 (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := w133911 lv w925231 it ho (a := fun y i => eval (η y) (w855738 (c i))) (w441847 lv p) (fun i => ⟨w182496 (fa i), w182496 (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (w855738 (c i)) * f y i' - eval (η y) (w855738 (c i')) * f y i)
      ⟨(v568754.w457948 D).sub_mem ((v568754.w457948 D).mul_mem (fa i).1 (m i').1) ((v568754.w457948 D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (w118748 ⟨y, e⟩)) (w416359 ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => w915672 (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => w855738 (c i), inv_ne_zero t0, fun i => ⟨hm i, (w584807 (fun μ => al (i, μ, ())) ((w294069 z _).trans (w599283 (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem w734900 (g : w265480 F) : w885589 F := fun D R q B b M w r η j κ _ f m l u v w357546 d v' => by
  have z : w524132 B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (w963061 g _).trans (w963061 g _)
  have a' := a.trans (w963061 g _)
  have : w219439 (w407511 z) w 0 := ⟨le_trans (by omega) l⟩
  have : w219439 (w407511 z) j 0 := ⟨le_trans (by omega) l⟩
  exact (w537612 lv w925231 it ho m.1 (le_trans z a') (by omega) u.2 w357546 d (fun k e _ => w345994 lv g q b m (e.trans (v191352 g (w294069 z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      w203318 h (((w599283 (by omega) _).trans (g.le _)).trans (w429721 g (j := 4) (k := 9) (by omega) B))

end w399838.w561525.w337339
