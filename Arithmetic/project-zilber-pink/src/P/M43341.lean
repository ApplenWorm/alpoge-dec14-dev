import P.M42829
import P.M44305
import P.M35156
import P.M57893
import P.M72322
import P.M18682
import P.M50068
import P.M99163

set_option autoImplicit false
noncomputable section
namespace w837530.v821721.w485877
open Matrix w581521 w175273 w175273.w892357 MvPolynomial Filter Topology Set w228282.v542856
open w810138 (w300491 w478944)
open w810138.F (w357546)
open w228282 (co w982834 w247873)
open w299695 (w042895 E w981314 Le)
open w399838.B (v996760)
open w056784.A (w219224)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : w042895 univ δ P) : ∃ P', w042895 univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem w425964 (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, w042895 univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : w981314 Y θ univ δ W :=
  ⟨{P | w042895 univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem w044465 {P : MvPolynomial κ ℂ} (h : w042895 univ δ P) {x y} (p : w478944 x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; w858241 (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem w782028 {𝒯} (fx : w299695.w409063) (w097175 : w810138.F.v827334 Y θ 𝒯) (hS : w810138.F.w989219 Y (w357546 θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : w056784.w992178 θ (w810138.F.dim Y (w357546 θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, w478944 (θ z) (θ p)) :
    v996760 W θ ((ω ^ w219224 (Fintype.card κ) + 1) ^ w219224 (Fintype.card κ)) := fun U F P hF hP => by
  have sY := w042137 hS.1
  have n0 := (fx.w398042 _ _ _ (fx.w602140 _ _ _ _ _ w097175).1).1
  have cl : ∀ Z, w810138.F.v556251 S (w357546 θ) Z ↔ w810138.F.v556251 Y (w357546 θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨w185545 ((w042137 h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => w756166 h s n) fun s => (w756166 hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (w042137 h u), z.2.2⟩,
      w042137 h⟩, fun h => w185545 h.2 fun p m n => w756166 h.1 (sY m) n⟩
  have w743629 : ∀ Z ⊆ S, w810138.F.w989219 S (w357546 θ) Z ↔ w810138.F.w989219 Y (w357546 θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have w542968 : w810138.F.v827334 S θ 𝒯 := ⟨fun p m => w097175.ne p (sY m), fun p m => w097175.w344779 p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := w097175.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := w756166 hS.1 m n
    exact d ((w044465 ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show w810138.F.dim S (w357546 θ) S = w810138.F.dim Y (w357546 θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (w743629 _))] at hd
  have n1 := fx.w398042 _ _ _ (fx.w602140 _ _ _ _ _ w542968).1
  have w450000 : ω ≤ ω ^ w219224 (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (w056784.A.w836429 _)).ne' ω
  have w144888 : w981314 S θ univ (ω ^ w219224 (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := w425964 (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : w810138.F.v556251 S (w357546 θ) {p ∈ S | θ p ∈ U} := w185545 (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := w144888
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have w249014 := fun {p} m => v288850 w542968.ne (p := p) m
  have i : ∀ {x Z}, w810138.F.v556251 S (w357546 θ) Z → x ∈ Z → {q ∈ S | w478944 (θ x) (θ q)} ⊆ Z := fun c u q v => (w418514 c (w042137 c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | w478944 (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, w906773 _⟩).2) (n1.2.1 _ cc).1)).trans
      (w056784.A.w956071 fx w542968 (w056784.A.w699329 fx w542968 ((w743629 S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (w450000.trans (Nat.le_succ _))) w144888).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | w478944 (θ x) (θ q)} := ⟨m, w906773 _⟩
  refine ⟨⟨⟨w249014 m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | w478944 (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => w249014 (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, w223984, y2, w501625⟩ := hF q c ((w418514 cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨w223984, y2⟩, rfl⟩, i (w249014 (l y2)) ⟨l c, w501625⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (w249014 m) ((w418514 (w249014 m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem w027485 {x y} : w478944 (L x) (L y) ↔ w478944 x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem w747850 {u : A → ℂ} (h : w448691 W θ k u) : w448691 W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem w285835 (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : v996760 W θ δ) : v996760 W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, w478944 (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, w027485 i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ w906773 _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, w223984, y2, w501625⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ w223984, (m y y2).1, by rwa [(m y y2).2, (m z w).2, w027485 i] at w501625⟩
end

def v749107 : w063846 := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem w616245 (w925231 : w006228) (w678970 : w492672) (l1 : w436873) (w921768 : w860035) (sep : w973852) {g r M Δ k : ℕ} (lv : w056784.v080436 7 g M) {𝔥} {T : w300491 (g + r)}
    (ad : w228282.w668408 𝔥 T) {u : w300491 (g + r) → ℂ} (fb : v996760 (w228282.v460018 𝔥 T) (co M) Δ) (w450000 : 0 < k)
    (w464246 : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → w300491 (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ w228282.v460018 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : w448691 (w228282.v460018 𝔥 T) (co M) k u) {p} (m : p ∈ w228282.v460018 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, w042895 univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ w228282.v460018 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := w678970 g v749107
  have : Subsingleton (w295602 B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have w894543 := lv.v177035 three_pos (w299695.w718892 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := w925231 B.D M lv.1 w894543
  obtain ⟨⟨-, -, ⟨_, _, w113447⟩, -⟩, ⟨_, w097175⟩, -, al⟩ := w921768 g M lv r B _ θ _ bs
  have w253539 : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, w271445⟩ := Function.ne_iff.1 (bs.model.ne _ w253539)
  have w539497 : ∀ z : B.P r, z.1 ∈ w982834 g r → B.v687841 z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ w253539⟩).1.2.1
  have w962180 := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, w539497 _ ad.1, fun _ _ _ _ => trivial, L.w889875⟩).1
  have w : ∀ z ∈ w228282.v460018 𝔥 T, (z, B.D.y₀) ∈ v460018 (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, w539497 _ h.1, L.w889875⟩
  let L : (w247873 g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : w247873 g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ w271445 (congrFun e (c, j))
  have e : ∀ z : B.P r, w228768 (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ v460018 (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 w894543 w113447 bs w097175 w962180 (al _ _ w962180).1
    (w285835 i t (fun z h => ⟨_, w z h, rfl⟩) fb) w450000 (fun ι _ Φ v a b => w464246 ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (w747850 i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem w368968 {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (w219224 n) :=
  (Le.pow .v952775 ((Le.add (.v570375 h) .v952775).mul (Le.add (.v570375 h) .v952775))).mul (Le.pow (Le.add (.v570375 h) .v952775) .v952775)
theorem w336686 (a : w481439) (x : w037870) (fx : w299695.w409063) (w678970 : w492672) (l1 : w436873) (w921768 : w860035)
    (lm : ∀ g M, w056784.v080436 7 g M → w228282.w018871.w779333 g M ∧ w228282.w018871.w464435 g M) (dg : w056784.w933264) (w676138 : w174642.w846000) : w417400 := by
  intro fst sec sr w807418 sep hh F w779923 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w735801 bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have w180261 := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M w180261).1
  have w285131 := lv.w131021
  have w011638 := w302158.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : w299695.w524132 N := lv.w744622.mono (by omega)
  have w085608 : E 95 M ≤ E 95 N := w299695.w689939 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨w085608, w299695.w718892 95 (by omega)⟩
  obtain ⟨a₂, a2, j, w630743, 𝒥, sc, w508402⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w735801 bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w735801 bal lv
  obtain ⟨𝒟, ε, w785716, d⟩ := w228282.w018871.w472684 a.l a.b (r := r + 0) lm (bN.E 95) ⟨w085608, w299695.w718892 95 (by omega)⟩
  have w750049 : w056784.w992178 _ (w810138.F.dim _ (w810138.F.w704162 𝒟.θ univ) _) _ _ := (dg _ M w180261 _ _ 𝒟 _ w785716 _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have w292559 := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le w785716.2.1
  rw [w228282.w018871.w122194 ε d, w299695.w579519, w299695.w579519] at w750049
  rw [w299695.w579519] at a1 fs w292559
  have w747348 : E 1 (R + M) ≤ E (1 + 95) N := w299695.up (w299695.w689939 1 (by omega))
  have w462446 : E 3 R ≤ E (1 + 95) N := w299695.up (w299695.w689939 3 (by omega))
  have w247127 : Fintype.card (w247873 (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := w299695.v791119 bN (Le.add (.v570375 (w299695.up w292559)) .v952775)
  replace w750049 := w056784.A.w992178.mono (w228282.w018871.w886097 ε d w750049) (w299695.v791119 (k := 126) bN (Le.pow (Le.add (.v570375
    (w299695.up (w299695.w689939 2 (show R ≤ N by omega)))) .v952775) (.v570375 (w299695.up le_rfl))))
  obtain ⟨⟨_, w097175⟩, -⟩ := a.b.w409611 _ (r + 0) M _ _ lm.good
  have w841755 := a.b.w860498 _ (r + 0) M _ _ lm.good
  have w763186 := (lm.w573453 _ _ _ ad).1
  have w623820 : w228282.v460018 𝔥 (v458770 e τ μ₀) ⊆ w810138.w059429 (w228282.w457624 _ _ M) (w228282.v460018 𝔥 (v458770 e τ μ₀)) := fun z h =>
    (w841755.sep z h.1 z h.1 (w906773 _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ w810138.w059429 (w228282.w457624 _ _ M) (w228282.v460018 𝔥 (v458770 e τ μ₀)), ∃ z ∈ w228282.v460018 𝔥 (v458770 e τ μ₀), w478944 (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((w841755.mem γ).1 u).2 z h.1⟩
  have fb := w782028 fx w097175 w763186 w247127 w750049 w623820 on
  obtain ⟨𝒢, g1, g2⟩ := w056784.A.w145985 fx w097175 w763186 w247127 w750049
  have w429742 := fun j => w368968 (j := j) (Nat.le_of_add_right_le w247127)
  have w066048 := fun j => Le.pow (Le.v570375 (le_refl (E (126 + 1) N))) (w429742 j)
  have w125775 : ∀ μ ∈ w175273.v202846 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ w175273.v202846 D μ₀, co M (v458770 e τ μ) = L (w228768 (co M) (fun y => w810138.w814753 M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := w508402 _ (w125775 μ u).2
    refine (p1 _ (w125775 μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine w056784.A.w281881 (w425964 (δ := E (127 + 1) N) (fun _ => And.left) fun p w043532 w119351 => ?_) (w029068 (m := 0) w779923 bN hN.le)
  have w785121 : ∀ μ ∈ V, v458770 e τ μ ∈ w228282.v460018 𝔥 (v458770 e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have w590779 : ∀ {w} {P : MvPolynomial (w247873 (g + g') (r + 0) M) ℂ}, w042895 univ w P → Le 99 (E 127 N) w → w042895 univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (w299695.v791119 bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ w810138.w059429 (w228282.w457624 _ _ M) (w228282.v460018 𝔥 (v458770 e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨w043532, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, w590779 (g1 P u) (w066048 _), v, fun _ ⟨_, μ, s, t⟩ => (w044465 (g1 P u) t).2 ((g2.le (w623820 (w785121 μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => w119351 ⟨w043532, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have w624511 := sr n D μ₀ h₀ g r B 𝔲 e R w302158
  obtain ⟨k, u, w450000, w456038, w464246, hb, u0, w986091⟩ := w807418 n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans w747348) (w630743.trans w747348)
    ⟨w624511.1.trans w462446, w624511.2.1.trans w462446, fun _ _ _ => (w624511.2.2.1 _ _ _).imp (·.trans w462446) (·.trans w462446), fun t v A z w i =>
      (w624511.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w462446) z)⟩ fs
    ⟨sc.w499379, sc.law, sc.low, fun y v => (sc.w013419 y v).imp fun _ z => ⟨z.1.trans w747348, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', w027485 i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ w997924 w693812 using fun z (h : z ∈ w228282.v460018 𝔥 (v458770 e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ w228282.v460018 𝔥 (v458770 e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (w997924 z h)) ((congrArg (co M) (w693812 z h)).symm.trans
    (eL _ (w997924 z h)))
  have w198004 : ∀ μ ∈ w175273.v202846 D μ₀, u (e.σ (ψ (v458770 e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, w592850, -, hT⟩ := x.w405855 B.D
  obtain ⟨w439279, _, _, c1, -, -, c2⟩ := w676138 _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (w384715 y v)).1
  obtain ⟨P, w047994, w260135, w645496⟩ := w616245 x.base w678970 l1 w921768 sep w180261 ad fb w450000 (fun ι _ Φ v w079063 ev => by
    let sh := w228282.w573246 g r g' 0
    have e1 : ∀ z ∈ w228282.v460018 𝔥 (v458770 e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← w693812 z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ w228282.v460018 𝔥 (v458770 e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have w646542 := fun z h => (w125775 _ (w997924 z h)).2
    have w158012 : AnalyticAt ℂ (fun v => w439279 (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, w802905, w538570, w179563⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        w079063 (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => w228282.w468798.Q.w957481 _ O w538570 ((c1 s t).comp (fun w y =>
        (w802905 w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (w802905 w y).1).symm.subst (motive := (· ∈ w810138.v232593 c.v674267))
          (w384715 _ (w646542 _ (w802905 w y).1)).1) v w179563
    refine w464246 ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (w079063 (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((w592850 _).2 ?_).comp w158012).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (w439279 z)) (e2 _ y)).trans (eT _ (w646542 _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (w646542 _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (w439279 z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (w747850 i tr hb) h ((w198004 _ u₁).trans_ne u0)
  have w475049 : k ≤ E 127 N := w456038.trans (w299695.up ((w299695.w689939 1 (w299695.v791119 (k := 1 + 95) bN (Le.add (.v570375 (w299695.w718892 _ (by omega)))
    (.v570375 le_rfl)))).trans_eq (w299695.w579519 _ _ _)))
  exact ⟨P, w590779 w047994 ((Le.pow (Le.add (w066048 _) .v952775) (w429742 _)).mul (.v570375 w475049)), mt (w044465 w047994 t).1 w260135, fun _ ⟨_, μ, s, t⟩ =>
    (w044465 w047994 t).2 (w645496 _ (w785121 μ s) ((w198004 μ (v2.le s).1).trans (w986091 μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end w837530.v821721.w485877
