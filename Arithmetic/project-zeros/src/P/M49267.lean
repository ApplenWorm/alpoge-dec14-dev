module

public import P.M20465
public import P.M73363
public import P.M73301
public import P.M69489
public import P.M42036
public import P.M17198
public import P.M17171
public import P.M38995
public import P.M10674
public import P.M88122
public import P.M74183
public import P.M30314
public import P.M12889
public import P.M52545
public import P.M19620

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w540824

variable {E : w541013 L}

theorem w858294 {Γ Δ : Type} {Y : w131897 → Γ} {Z : w131897 → Δ} (h : w704569 Y Z) {y : E.w.W.M.F} (hy : v050344 Y y) :
    v050344 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem w897208 {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem w342624 (x y : E.w.W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem w344021 (E : w541013 L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.v885041 x) - 2 * w225675 y * dist x.w219048 x'.w219048 ≤ E.S.b y (E.S.v885041 x') := by
  have h0 : E.S.v485645.w907786 (E.S.v485645.v885041 x) = 0 := (E.S.v485645.w453492 x x).2.1
  have w918091 : E.S.v485645.w907786 (E.S.v485645.v885041 x') = 0 := (E.S.v485645.w453492 x' x').2.1
  have hd : dist (E.S.v485645.v885041 x) (E.S.v485645.v885041 x') ≤ dist x.w219048 x'.w219048 := (E.S.v485645.w453492 x x').1
  have hl := E.S.v485645.w388680 y h0 w918091
  have hy : 0 ≤ w225675 y := dist_nonneg
  have : 2 * w225675 y * dist (E.S.v485645.v885041 x) (E.S.v485645.v885041 x') ≤ 2 * w225675 y * dist x.w219048 x'.w219048 :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.v485645.b y (E.S.v485645.v885041 x) - _ ≤ E.S.v485645.b y (E.S.v485645.v885041 x')
  linarith

theorem w367915 (F : E.w168529) (j : Fin F.S.r) (ω : w131897) :
    F.X.X' j ω = w873665 F j ω + v349236.w785909.w249855 (F.S.N j) (F.X.U ω j) := by
  unfold w873665
  exact (sub_add_cancel _ _).symm

theorem w352320 (F : E.w168529) : w369767 (F.X.X 0) := by
  have h := F.X.w536483 0 (Nat.zero_le _)
  have h1 := w369767.v206528 (w369767.snd h)
  exact (w834876.1 h1).1 ⟨0, by omega⟩

theorem w594012 (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  w369767.v206528 (F.X.w536483 F.S.r le_rfl)

theorem w830413 (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j) := by
  have h := F.X.w536483 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → w778835 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) ≃
      ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j) × w778835 E.w.D F.S.w245590) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - v349236.w785909.w249855 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + v349236.w785909.w249855 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : w369767 (v908891 (fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    w063112.w523873 h e
  exact w369767.v206528 h2

theorem w999721 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    dist (F.u ⊞₂ w536291 F) (w425992 F ⊞₂ w536291 F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := w455153 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega : c₁ + 10 ≠ 0)).trans hZc
  have w958299 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (w346616.w205903.w037822 E).trans hZT
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)]
  have w671926 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have w009678 : 2 ≤ E.w229224 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.w562341.trans F.w206267
  have w577631 : ∀ j, w733139 E.w E.sc E.w229224 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.w881334, E.g, E.w654594, E.w989337, w346616.w205903.w608962 F j⟩
  have w223311 : ∀ i : Fin F.S.r, w668408 E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have w732630 : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.w208730 (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.w871329 F.r le_rfl] at h1
    exact h1
  have w600352 : w369767 fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j) := w830413 F
  have w969483 : ∀ i : Fin F.S.r, w369767 fun ω => (w873665 F i ω, F.X.U ω i) := fun i =>
    (w834876.1 w600352).1 i
  have w129980 : ∀ i : Fin F.S.r, w369767 (w873665 F i) := fun i => w369767.v206528 (w969483 i)
  have w492985 : ∀ i : Fin F.S.r, w369767 fun ω => F.X.U ω i := fun i => w369767.snd (w969483 i)
  have hUX' : ∀ i : Fin F.S.r, w369767 (F.X.X' i) := fun i =>
    (w834876.1 (w594012 F)).1 i
  have w818282 : ∀ i : Fin F.S.r, w704569 (F.X.X' i) fun ω => (w873665 F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [w367915 F i ω, w367915 F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.w293067 (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.w293067 (F.e i) F.S.w245590 (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • w851296 E.w.W (w873665 F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, w521195 (a i) := fun i => E.ℛ.w252960 (F.X.X' i) (w577631 i) (w223311 i) (hUX' i)
  have w132225 : ∀ i, w521195 (a' i) := fun i => E.ℛ.w252960 _ (w577631 i) F.w243707 (w492985 i)
  have w369194 : ∀ i, w521195 (b i) := fun i => (w386961 (w129980 i).1 : w521195 (w851296 E.w.W (w873665 F i))).smul _
  have w133564 : ∀ i, w521195 (c i) := fun i => (E.w.toExt.w038301).2.1 _ _ (w132225 i) (w369194 i)
  have haF : ∀ i, v050344 (fun ω => (w873665 F i ω, F.X.U ω i)) (a i) := fun i =>
    w858294 (w818282 i) (E.ℛ.fix (F.X.X' i) (w577631 i) (w223311 i) (hUX' i))
  have w084670 : ∀ i, v050344 (fun ω => (w873665 F i ω, F.X.U ω i)) (a' i) := fun i =>
    w858294 (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (w577631 i) F.w243707 (w492985 i))
  have hbF : ∀ i, v050344 (fun ω => (w873665 F i ω, F.X.U ω i)) (b i) := fun i =>
    (w140289 _).1.smul _ _ (w858294 (fun ω ω' h => congrArg Prod.fst h) (w866599 (w129980 i).1))
  have hcF : ∀ i, v050344 (fun ω => (w873665 F i ω, F.X.U ω i)) (c i) := fun i =>
    (w140289 _).1.box _ (w084670 i) _ (hbF i)
  have w414016 : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q), w668408 E.w E.sc F.m' q → w369767 X →
      w225675 (E.ℛ.w293067 (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := w920300.v476373.w353427 E.ℛ hc1 w009678 (w577631 i) hq hX
    refine w897208 dist_nonneg (h.trans ?_) w414016
    nlinarith
  have hna : ∀ i, w225675 (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (w223311 i) (hUX' i)).trans (by nlinarith)
  have w828628 : ∀ i, w225675 (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.w243707 (w492985 i)
  have hnb : ∀ i, w225675 (b i) ≤ E.sc.T := by
    intro i
    have hq := (w223311 i).2
    have hF := w541013.w881223 E (w873665 F i) (w129980 i)
    have hcard : Real.log (Fintype.card (w778835 E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (w778835 E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [w778835, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have w707145 : w225675 (w851296 E.w.W (w873665 F i)) ≤ E.sc.T :=
      w897208 dist_nonneg (by rw [hF, hcard]; exact hq) w857782
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one w671926, hA]
      exact F.w364546 i
    show w225675 (s i • w851296 E.w.W (w873665 F i)) ≤ E.sc.T
    rw [w903466.w889675]
    calc (s i : ℝ) * w225675 (w851296 E.w.W (w873665 F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 w707145 dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, w225675 (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := w342624 (E := E) (a' i) (b i)
    have := w828628 i
    have := hnb i
    show w225675 (a' i ⊞₂ b i) ≤ _
    nlinarith
  have w958878 : ∀ i, w225675 (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E w371426 F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := w023890.w554884 E.w (fun i ω => (w873665 F i ω, F.X.U ω i)) w600352 a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN w369194 w133564 haF hbF hcF hna w958878 hnc hd
  have h2 := w023890.w554884 E.w (fun i ω => (w873665 F i ω, F.X.U ω i)) w600352 a' b c
    (10 * E.sc.T ^ 2) 0 w132225 w369194 w133564 w084670 hbF hcF (fun i => (w828628 i).trans (by nlinarith)) w958878 hnc hd'
  rw [mul_zero] at h2
  have w739633 : dist (w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c) = 0 := by
    have := sq_nonneg (dist (w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c))
    have h3 : dist (w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have w890153 : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (w732630 i), Real.coe_toNNReal _ (div_nonneg (w732630 i) w671926.le)]
    field_simp
  have hτ : w536291 F = E.A • w381257 Finset.univ b := by
    rw [w883580.w024786]
    unfold w536291
    congr 1
    funext i
    rw [w890153 i, ← smul_smul]
  have hu : F.u = E.A • w381257 Finset.univ a := rfl
  have w459517 : w425992 F = E.A • w381257 Finset.univ a' := rfl
  have hX : F.u ⊞₂ w536291 F = E.A • (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) := by
    rw [hu, hτ, w658576]
  have hX' : w425992 F ⊞₂ w536291 F = E.A • (w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b) := by
    rw [w459517, hτ, w658576]
  rw [hX, hX', w903466.w889043]
  have w631905 := dist_triangle (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c)
    (w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b)
  rw [dist_comm (w381257 Finset.univ c), w739633, add_zero] at w631905
  have h0 := dist_nonneg (x := w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (y := w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b)
  have hsq : dist (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ a' ⊞₂ w381257 Finset.univ b) ^ 2 ≤
      dist (w381257 Finset.univ a ⊞₂ w381257 Finset.univ b) (w381257 Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 w631905 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end w540824

open w540824 in
theorem w768007 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 (F.u ⊞₂ w262893.w536291 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (w262893.w425992 F ⊞₂ w262893.w536291 F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := w540824.w999721 (L := L)
  obtain ⟨c₂, h₂⟩ := w541013.w776504 (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.w740982 F.v) (F.X.X 0) F.w988617 (w352320 F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ w262893.w536291 F with hx
  set x' := w262893.w425992 F ⊞₂ w262893.w536291 F with hx'
  have hb := w344021 E F.B x x'
  have w829029 : dist x.w219048 x'.w219048 ≤ dist x x' := w357961.w560912.w473092 (w883580.Field.w497036.w596072 E.w.tov166225) x x'
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w404670 : (0 : ℝ) < E.sc.T := by linarith
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)]
  have w806963 : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ w081952 (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega)).trans w806963
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.w713121).trans hZT
  have he0 : 0 < E.sc.e := E.sc.w126749
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ E.w229224 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have w143865 : 0 ≤ w225675 F.B := dist_nonneg
  have hnB : w225675 F.B ≤ E.Z := (pow_le_pow_iff_left₀ w143865 w019127.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have w750152 : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * w225675 F.B * dist x.w219048 x'.w219048 ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB w829029 dist_nonneg w019127.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have w212281 : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have w395399 : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * w395399
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end w920300.w541013.w262893

end
