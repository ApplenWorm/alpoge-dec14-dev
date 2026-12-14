import P.M06671
import P.M99357
import P.M60696

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w056380 w712394)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
variable {D : w063846} {g : w207321} {d e : Type} [Fintype d] [Fintype e]

structure v930451 (c₀ : ℕ) (R : w682678 D g) (h : MvPolynomial d ℂ) (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) (A : Set Γ) (a : w901829 g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  w511153 : w925139 h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, w217210 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.v014755 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, w175802 v393366 k a (a.v481252 γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (v089970 (R.ρ j γ).1 (R.pt j (a.β 0)))
  w596958 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.w632472 (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem w382307 (α γ : D.w499190 3) (y : w295602 D.n ℝ) : v089970 (α * γ * α⁻¹).1 (v089970 α.1 y) = v089970 α.1 (v089970 γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, w963817, w963817, Subgroup.coe_inv, w303234]
theorem v905798 (γ : D.w499190 3) : w323984 D.L D.y₀ γ.1 := (((L.w229411 D 3).1 γ.1).1 γ.2).1

def w918861 (α : Bool → D.w499190 3) (R : w682678 D g) : w682678 D g where
  pt j v := v089970 (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨w893910 _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (w382307 _ _ _).symm⟩
  w464246 j := by
    obtain ⟨c⟩ := w589918 D
    obtain ⟨F, -, hF⟩ := v783488.w309628.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (v783488.w690583.v957874 c.B.mulVecLin _).comp ((c.w499379 _ (v905798 (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((v783488.w690583.v957874 F _).comp (R.w464246 j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (w893910 _ (R.mem j v h).1)).2.2

theorem w736449 {n : ℕ} {x : w427199 n ℤ} : w217210 4 x 1 ↔ ∃ z : w427199 n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : w508236 D.n} {y : w295602 D.n ℝ} {Y : ℝ}
theorem w599009 (γ : D.w499190 3) (h : D.w496948 U y) : D.w496948 (U.map (w430843 γ.1).mulVecLin) (v089970 γ.1 y) ∧
    D.v804134 (v089970 γ.1 y) = (D.v804134 y).map (w430843 γ.1).mulVecLin ∧ (D.v970510 U y → D.v970510 (U.map (w430843 γ.1).mulVecLin) (v089970 γ.1 y)) := by
  have := L.w748808 D D _ U y ((L.w229411 D 3).2 _ (v905798 γ)) h
  rw [v286093.w555126] at this
  exact ⟨this.1, this.2.2.2⟩
theorem w132677 (γ : D.w499190 3) (h : w261936 D U y) : w261936 D (U.map (w430843 γ.1).mulVecLin) (v089970 γ.1 y) := by
  obtain ⟨a, b, -⟩ := w599009 γ (L.w115923 h.1)
  refine ⟨⟨a.1, a.2.1, v286093.w035153 h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.w954675.w059037 (L.w787498 (v905798 γ)) x x'⟩
theorem w854929 (γ : D.w499190 3) : v721114 D y Y → v721114 D (v089970 γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := w599009 γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.w656176 ℚ γ.1⁻¹ *ᵥ ·) (show L.w656176 ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.w619373 γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    v286093.w497516 (v905798 γ) h4, h5⟩

variable {c₀ : ℕ} {R : w682678 D g} {h : MvPolynomial d ℂ} {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} {A : Set Γ} {a : w901829 g}
theorem v930451.v481252 (P : v930451 c₀ R h S Γ A a Y) (α : Bool → D.w499190 3) : v930451 c₀ (w918861 α R) h S Γ A a Y :=
  ⟨P.two, P.w511153, fun γ m j => (w736449.1 (P.four γ m j)).elim fun z e => w736449.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (w382307 _ _ _)).mpr (w829259 (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.w596958 m Q a1 a2 a3).imp fun _ ⟨⟨_, w747348, w583709, w462446⟩, w810668⟩ =>
      ⟨⟨_, (w132677 (α false) ⟨w747348, w583709⟩).1, (w132677 (α false) ⟨w747348, w583709⟩).2, v286093.w497516 (v905798 _) w462446⟩, w810668⟩⟩
theorem w672020 (c : w925139 h S Γ) {p : w052118 g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ w869194 R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (w055503 c p m)).1⟩
theorem v930451.w113447 (P : v930451 c₀ R h S Γ A a Y) (w002935 : w328428) : w161820 c₀ R Γ (w869194 R S) A a Y :=
  ⟨P.two, w002935 D g R d e h S Γ P.w511153.1 P.w511153.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ w672020 P.w511153.1 a⟩, P.ch, P.w596958⟩

theorem w305471 (c : w925139 h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : v996760 g e) (a : w901829 g), (b, q') ∈ S ∧ a.v014755 ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := w498258 c (w055503 c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, w660186, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, w660186 b (mem_ball_self hr), ⟨two_pos, w768494 (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => w055503 c _ (w660186 _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem w919658 {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def w076158 : Prop := ∀ (D : w063846) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 g (Option d) e)) (Γ : Subgroup (w467740 g)), 2 ≤ X → v074912 X h →
  MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, w217210 4 (R.ρ j γ).1.1 1) → w080832 X S Γ →
  w864335 R c₀ X S → ∃ r y n β w443008 T A a, w482298 R (w965520 h) S Γ X r y n β w443008 T ∧ v930451 c₀ R (w965520 h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.w499190 3, ‖v089970 α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (v089970 (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, w977758 D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem w535883 (w258432 : v783488.w106873) (bp : w810138.w527224.w380002) (ind : w810138.w527224.w226838) (us : w607295) (w590905 : w813854) (w059037 : w459012) (w905648 : w660163) (ch : w722121) : w076158 := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := w590905
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := w755921 us D
  obtain ⟨c₄, w905648⟩ := w905648 D
  obtain ⟨c, hc⟩ := w712394 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX w240261 hz hS hcon h4 hO hA => ?_⟩
  have hH := w055503 hS
  obtain ⟨n1, w570428⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, w713276, hD, ho, hfin, hnon, hcard, hsep, w775088⟩ :=
    bp d h X hX w240261 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := w713276 a (mem_ball_self hε) I w056380
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w722820 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, w112801, hc0, hR, hk, w706694, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg w722820))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (w258432 _ _ e _ S Γ hS hcon.nonempty _ hb)
  have w625366 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, w774620, hV2, hV4, w106164⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at w625366 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have w042049 : 0 ≤ c₄ * (2 * Z) := by positivity
    have w182631 : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 w570428 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w657596 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w809222 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact w919658 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (w177209 γ p.2.1) = v089970 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', w175802 v393366 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ w112801).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ w112801).1 a' s).1.1).le) j
  obtain ⟨w545084, h₀⟩ := w706694 0 (mem_ball_self w112801.1)
  obtain ⟨ε', hε', w752278⟩ := w305471 hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have w473951 := w713276 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : w617739 r y I ∈ ball (w617739 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨w285666, w751357⟩ := w059037 _ d e _ S Γ X r y hS hO w473951
  obtain ⟨T₀, hT₀, hTS, w795275⟩ := hO (w617739 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, v782116 S r y β ∧ β I = w468274 γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', w747348, w583709, t, w462446, w810668⟩ := w752278 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := w285666 I w056380 _ (hS.w050415 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have w033666 := w829259 (R.ρ j γ) (hf g R a'' w747348 t w462446 j)
    rw [w583709, w810668, ← hact _ hq', ← hact _ hq, ← e0] at w033666
    rw [e1]
    exact w318824 (hm _ h₀ j) (hm _ (hS.w050415 γ hγ _ hq) j) w809222 (w149456 (by positivity) (by positivity) e2 w033666)
  choose β γ hγ hβ w800312 w152810 using h1
  have h2 := fun i => (w751357 _ (hβ i)).2
  choose w443008 T hT hp0 hpX hper using h2
  have hM := fun i j => w905648 (w443008 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.w464246 j).comp (w768494 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, w443008, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, w473951, hT₀, hβ, fun β' hβ' => ?_, w285666, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨w112801, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (w706694 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ w710219 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I w056380
    obtain ⟨δ, hδ, hmem⟩ := w795275 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (w751357 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [w800312, Equiv.symm_apply_apply, ← w559825 _ _ _ (hH _ hq), w408542 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (w177209 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact w318824 (hs₀ j) (w893910 _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (w809222.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := w706694 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (w775088 m Q hQ w710219)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := w775088 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 w570428)⟩
  · have w939158 := hm _ ((hβ i).2 I w056380) j
    have hp : ((w443008 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact w919658 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨w318824 (hs₀ j) (w893910 _ (hs₀ j)) hVW (w149456 (by positivity) hV0 (w149456 hV0 hV0 (w152810 i j) (w318824 w939158
      (w893910 _ w939158) hp (hM i j).2.2.2.1)) (w829259 _ (w203570 (w152810 i j)))), fun b hb => w318824 (hs₀ j) hb.1 w657596
      (w149456 hV0 hV0 (w152810 i j) (w318824 w939158 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end w581521.w399875.w497977
