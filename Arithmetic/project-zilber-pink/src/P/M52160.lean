import P.M33731
import P.M59628
import P.M04030
import P.M90645
import P.M75036
import P.M67588
import P.M10160
import P.M26085

set_option autoImplicit false
noncomputable section
namespace w175273.J
section
open w581521 w581521.L w175273.L w892357 Matrix Polynomial
open w581521.w234091.w544874 (w426023 w900012 v908891 w055416 w005403 w133794 w584070 w416178 w939346 w719340)
open w581521.w234091.w475849 (mono v777704)
open w228282 (w228578 v482476 w419489)
open w399838.K (Sc o097893)
open w399838.w693945 (w789735)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def w452652 (D : w063846) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∀ U N, D.w496948 U (v089970 γ y) → D.v699124 U N → w234091.w591806 U (C * N ^ 2)
theorem w888401 {D : w063846} {b c : ℕ} (h : w399838.w889363 D b) (k : w399838.w509102 D b c) : w452652 D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := w234091.w229290 d
    refine w234091.w006108.w487574 p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def w697783 {E E₂ : w063846} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', w219439 E N y y' → ∃ G, E₂.w668408 G (w426023 e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.v699124 G N') ∧ ∀ w, E₂.w668408 G (w426023 e y' w) → w ∈ E.v460018 (E.v804134 y) y
theorem w123457 (𝔰 : Sc) {E E₂ : w063846} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : w234091.w028215 e) (x : w037870) {c a b : ℕ} (R : w452652 E c) (ha : w789735 E a)
    (hb : w789735 E₂ b) (w674330 : w399838.K.w219439 𝔰 c 5) (w399631 : w399838.K.w219439 𝔰 a 5) (w514551 : w399838.K.w219439 𝔰 b 5) : ∃ k, w399838.K.w219439 𝔰 k 12 ∧ w697783 e k := by
  obtain ⟨k, w532452, hk⟩ : ∃ k, w399838.K.w219439 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨o097893 𝔰 _ _⟩, fun N => by
      have := (w399838.w682172.w717619 (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, w532452, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := v286093.v159054 x.lv x.w599009 g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (v286093.w497516 g d)) (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, w731638⟩ := w111110 q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.w668408 G (w426023 e (v089970 γ v) (v089970 γ y)) := ⟨(w719340 q _ _).2 ⟨m'.1, o'.1⟩, g1, (w731638 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, w807418⟩ := (hb _ _ g2).1 _ (w115923 ad)
  have p := (((x.lv E₂ 3).1 _).1 ((w005403 q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : v089970 (v908891 e (η * γ⁻¹) γ⁻¹) (w426023 e (v089970 γ v) (v089970 γ y)) = w426023 e (v089970 η v) y := by
    rw [w055416, ← v286093.w963817, ← v286093.w963817, inv_mul_cancel_right, inv_mul_cancel, v286093.v834731]
  have w570428 := (v286093.v159054 x.lv x.w599009 p (w115923 ad)).1
  refine ⟨_, e1 ▸ ⟨w570428.1, w570428.2.1, v286093.w035153 ad.2.2⟩, ⟨N', nb.trans (hk _), v286093.w497516 p w807418⟩, fun w u => ?_⟩
  have u1 := v286093.w035153 (γ := (v908891 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : w426023 e (v089970 η v) w = v089970 (v908891 e (η * γ⁻¹) γ⁻¹) (w426023 e (v089970 γ v) (v089970 γ w)) := by
    rw [w055416, ← v286093.w963817, ← v286093.w963817, inv_mul_cancel_right, inv_mul_cancel, v286093.v834731]
  rw [v924111, e2, ← v286093.w963817, inv_mul_cancel, v286093.v834731] at u1
  have w247127 := ((w719340 q _ _).1 u.1).2
  obtain ⟨w', w187560, w850106⟩ := t.ge (show v089970 γ w ∈ _ from ⟨v286093.w688049 g w247127, by simpa using sub_mem m'.2 ((w731638 _ _).1 u1).2⟩)
  have := congrArg (v089970 γ⁻¹) w850106
  rw [← v286093.w963817, ← v286093.w963817, inv_mul_cancel, v286093.v834731, v286093.v834731] at this
  exact w208748 hm (this ▸ w187560)
variable {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem w058950 (𝔰 : Sc) (a : w481439) (l1 : w436873) (w419095 : w228282.w642562.w886607 𝔲) (x : w037870) (w749342 : w432984) {B₂ : w892357 (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : w234091.w028215 e) {E₂ : w063846} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : w697783 e₂ c)
    (w731930 : w837530.w712905 r B B B₂ e e₂ c') (w669737 : w228282.w591806 𝔲 N₀) (w674330 : w399838.K.w219439 𝔰 c 12) (w399631 : w399838.K.w219439 𝔰 c' 3) (w514551 : w399838.K.w219439 𝔰 N₀ 0) :
    ∃ k : ℕ, w399838.K.w219439 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, w228282.w642562.w775760 𝔲 N s.1 p.1 → w219439 B.E N (B.v687841 p) (B.v687841 s) →
      ∀ z ∈ v460018 (v482476 g 𝔲, ⊥) p, ∀ γ₁ γ, w419489 γ₁ → w419489 γ → ∀ δ₁ ∈ B.D.w499190 3, ∀ δ ∈ B.D.w499190 3,
        w096865 e 𝔲 (v481252 γ₁ δ₁ s) ((N + 2) ^ k) (v481252 γ δ z) := by
  have w109143 := w228282.w334846.w216120 (g := g) a.G a.l w419095 w669737 g r
  obtain ⟨k, w532452, hk⟩ : ∃ k, w399838.K.w219439 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨o097893 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (w399838.w682172.w717619 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, w532452, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ w011662 z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, w731638⟩, w969539⟩ := hc N _ _ w011662
  obtain ⟨U, u1, w780697⟩ := w731930 G
  obtain ⟨n₂, w991243, u4⟩ := u1 _ _ (w115923 g1) w731638
  obtain ⟨𝔥, h1, h2⟩ := w109143 𝔮 _ n a1 a2
  obtain ⟨w617143, w020316, -⟩ := w396265 a l1 w419095 hp hz
  have w747348 : w668408 (𝔥, U) (w403562 e s z) := (w780697 𝔥 s z).2 ⟨(h2 _ hs.1 _ w617143.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (w058938.le hz.2.2)]⟩
  have w583709 : w117227 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨w228282.w622667 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((w991243.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.w055765 g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, v481252 γ₂ (v908891 e δ₁ δ) (w403562 e s w) = w403562 e (v481252 γ₁ δ₁ s) (v481252 γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (w055416 _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (w749342 _ (r + r) B₂).1 γ₂ i₂ _ ((w005403 q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, w570428⟩ := (L _ _).1 w747348
  obtain ⟨-, w823203, w748634, -⟩ := t2 _ n1
  refine ⟨l, e2 z w617143 ▸ w823203 w747348, t1 _ w583709, fun w h u => ?_⟩
  have w247127 := (w031880 w749342 l1 w419095 (w228282.w208700 a.l i) (inv_mem d) h).1
  have w187560 := w764554 a (w228282.w208700 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at w187560
  obtain ⟨v, v1, v2⟩ := w748634.ge ((((L _ _).1 (w823203 w747348)).2 _).2 u)
  have v3 := congrArg (v481252 γ₂⁻¹ (v908891 e δ₁ δ)⁻¹) v2
  rw [w764554 a i₂ _ (((L _ _).2 n1).2.1 v1), ← w187560, ← e2 _ w247127, w764554 a i₂ _ ⟨((a.l.w055765 g r g r).1 _ _).1.2 ⟨hs.1, w247127.1⟩,
    (w719340 q _ _).2 ⟨hs.2, w247127.2⟩⟩] at v3
  obtain ⟨w490815, w269817⟩ := (w780697 𝔥 s _).1 (v3 ▸ (w570428 v).1 v1)
  obtain ⟨T, v6, w623771⟩ := (h2 _ hs.1 _ w247127.1).1 w490815
  refine (w031880 w749342 l1 w419095 i d w617143).2.1.le ⟨_, w020316.ge ⟨⟨w247127.1, ?_⟩, w969539 _ w269817⟩, w187560⟩
  simpa [w240665] using sub_mem (a3 _ (w228282.w529582 _ hs.1) T v6.1 w623771).2 (w228282.w819045 le_sup_right v6.2)
end

open w581521 w175273.L w892357 MvPolynomial
open w810138 (w478944)
open w228282 (w419489 w145791)
open w228282.N (w011656)
open w299695 (w042895 w981314)
theorem w950852 {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → w478944 (fun i => eval x (u i)) x' → w478944 (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 w253539 ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← w145791 hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, w145791 (hu _), w145791 (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← w145791 hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, w596062⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 w253539)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) w596062)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem w238411 (Y : w228282.B.v479324) (hM : 0 < M) (h2 : 2 ∣ M) (D : w228282.v974137 g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : w810138.w467740 (g + r)}
    (h : w419489 γ) : ∃ u : Fin D.n → MvPolynomial (w228282.w247873 g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ w228282.w982834 g r, w478944 (fun i => eval (w228282.co M T) (u i)) (D.θ (w810138.v089970 γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.w536674 hM h2 h
  refine ⟨fun i => aeval (fun k => C (w810138.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : w228282.co M (w810138.v089970 γ.1 T) = s • fun k => eval (w228282.co M T) (C (w810138.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← w228282.w334846.w416130, e']
  exact (w145791 (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem w941863 (cn : w964983.w731612) (w092225 : w964983.w388141) {D : w063846} {k m : ℕ} {θ : w295602 D.n ℝ → Fin m → ℂ} (bs : w240050.w053045 M k θ) {δ : w473129 D.n}
    (h : w581521.w323984 D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, w478944 (fun j => eval (θ y) (w j)) (θ (v089970 δ y)) := by
  choose w w247127 w187560 using fun j => bs.2.2.2.2 1 (w964983.v276258 D δ k (θ · j)) (by rw [mul_one]; exact ((w092225 D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, w247127, fun y m => ⟨_, pow_ne_zero k (w964983.P.w733844 cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← w187560 j y m, w964983.v276258, mul_div_cancel₀ _ (pow_ne_zero k (w964983.P.w733844 cn h m).1)]
theorem w410458 (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (w092225 : w964983.w388141) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (w841755 : w228282.w521616 g r M 𝒯)
    (D : w228282.v974137 g r M 𝔲) {k₀ m R d : ℕ} {θ : w295602 B.D.n ℝ → Fin m → ℂ} (bs : w240050.w053045 M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : w981314 (B.X r) (w228768 D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : w419489 γ) (δ) (j : δ ∈ B.D.w499190 3)
    (Z : w228282.w380327 g r M 𝔲) (w485701 : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (w228282.w247873 g r M × Fin m) ℂ),
      (∀ k, w042895 Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (w228768 (w228282.co M) θ z) (f k) = 0) ↔ z ∈ v481252 γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, w570428⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k w456038 w475049 using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, w780697⟩ := w238411 (w228282.w334846.v627290 a.G a.l a.b) hM h2 D w570428 (w228282.w208700 a.l i)
  obtain ⟨w, w247127, w187560⟩ := w941863 x₀.cone w092225 bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => w950852 u1 w247127 (w475049 P)
  have w822701 := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (w456038 c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (w485701 c.1).trans_le d2, (w822701 c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨w942810, hb, -⟩ := bs.1
  have e := w764554 a (w228282.w208700 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have w207706 : ∀ P, (∀ c, eval (w228768 (w228282.co M) θ z) (f P c) = 0) ↔ eval (w228768 D.θ θ (v481252 γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (w841755.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (w780697 _ h.1) (w187560 _ h.2)
  have w372155 : ∀ j, w228768 (w228282.co M) θ z ∘ (·, j) = θ z.2 j • w228282.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, w501625⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' w207706).trans ⟨fun v => ⟨_, ⟨(w031880 w749342 l1 D.symm (w228282.w208700 a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [w764554 a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, w372155, w145791 (w822701 _), map_sub, ← w011656, ← w011656] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ w501625))
  · rw [Sum.elim_inr, eval_rename, w372155, w145791 (w822701 _), map_sub, ← w011656, ← w011656, v.2, sub_self, mul_zero]
end w175273.J
