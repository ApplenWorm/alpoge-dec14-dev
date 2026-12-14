import P.M31229
import P.M00471
import P.M57231

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w226910)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.G (w785669 w075585)
variable {D : w063846}

theorem w118237 {n : ℕ} {A : w427199 n ℤ} {B B' : ℝ} (h : w488775 B A) (l : B ≤ B') : w488775 B' A := fun i j => (h i j).trans l
theorem w962675 {B : ℝ} (h : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (one_le_two.trans h) c.succ_ne_zero
theorem w920146 {y : w295602 D.n ℝ} {Y Y' : ℝ} (h : Y ≤ Y') : v721114 D y Y → v721114 D y Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem w305434 {n : ℕ} (l : ℕ) (a b : w427199 n ℤ) : w293067 l (a * b) = w293067 l a * w293067 l b := Matrix.map_mul (f := Int.castRingHom (ZMod l))
theorem w127714 (l : ℕ) (α δ x : D.w499190 3) {v : w427199 D.n ℤ} {w : w427199 D.n (ZMod l)} (h : w293067 l x.1.1 * w293067 l v = w * w293067 l x.1.1) :
    w293067 l (δ * x * α⁻¹).1.1 * w293067 l (α.1.1 * v * α.1⁻¹.1) = w293067 l δ.1.1 * w * w293067 l δ.1⁻¹.1 * w293067 l (δ * x * α⁻¹).1.1 := by
  have k : ∀ (γ : D.w499190 3) (z : w427199 D.n (ZMod l)), w293067 l γ.1⁻¹.1 * (w293067 l γ.1.1 * z) = z := fun γ z => by
    rw [← mul_assoc, show w293067 l γ.1⁻¹.1 * w293067 l γ.1.1 = 1 from (L.w619373 γ.1).2, one_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, w305434, mul_assoc, k]
  rw [← mul_assoc (w293067 l x.1.1), h, mul_assoc]

theorem w326220 {G : Type} [Group G] (σ σ' : G →* D.w499190 3) (h : ∀ γ, w217210 4 (σ γ).1.1 1) (h' : ∀ γ, w217210 4 (σ' γ).1.1 1)
    (y : w427199 D.n ℤ) : w619806 fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 := fun γ => by
  obtain ⟨p, hp⟩ := w736449.1 (h γ)
  obtain ⟨q, hq⟩ := w736449.1 (h' γ⁻¹)
  rw [map_inv] at hq
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (w395834 : w864606) (gp : v508713) (D : w063846) (c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.w499190 3) (A : Set G)
    (y : w427199 D.n ℤ) (o : G → w427199 D.n ℤ) (Y B : ℝ) (K m : ℕ), (∀ γ, o γ = (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) → B = Real.exp Y ^ c₁ →
    Submonoid.closure A = ⊤ → (∀ γ, w217210 4 (σ γ).1.1 1) → (∀ γ, w217210 4 (σ' γ).1.1 1) → 2 ≤ Y → 2 ≤ B → w488775 B y → w681938 σ A B →
    w681938 σ' A B → 0 < m → (m : ℝ) ≤ B ^ c₂ → ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ w219439 → ∀ v v' : w427199 D.n (ZMod l), ((∀ γ, w293067 l (o γ) * v = v' * w293067 l (o γ)) → l ∣ m) →
        w046834 K c fun γ => w293067 l (o γ) * v = v' * w293067 l (o γ) := by
  obtain ⟨c₃, w395834⟩ := w395834 D
  obtain ⟨c₄, gp⟩ := gp D.n
  obtain ⟨c, hc⟩ := w857491 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 w066881 => ?_⟩
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := w395834 G σ σ' A y _ hB hy s s'
  obtain ⟨w219439, n1, w570428, w074350⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (w326220 σ σ' f f' y) (hB.trans (w962675 hB _))
    fun k γ hw => w118237 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * w219439, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul w066881 w570428 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (w074350 l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (w785669 (fun _ k => sub_eq_zero.2 k) (by omega))

def w932892 (W : ℝ) (p : ℕ → Prop) : Prop := ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp W ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → p l
theorem w932892.mono {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, p l → p' l) : w932892 W p → w932892 W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l (c l x y)⟩
theorem w932892.v817128 {W : ℝ} {q : Prop} {p : ℕ → Prop} (l : 0 ≤ W) (h : q → w932892 W p) : w932892 W fun l => q → p l := by
  by_cases k : q
  exacts [(h k).mono le_rfl fun _ a _ => a, ⟨1, one_pos, Nat.cast_one.trans_le (Real.one_le_exp l), fun _ _ _ a => absurd a k⟩]

theorem v122109 (w180622 : w231960) (w002935 : w328428) (gp : v508713) (w395834 : w864606) (w968166 : w276189) (en : w793860) (w902116 : w641763) (D : w063846) (c₀ : ℕ) : ∃ c : ℕ,
    ∀ (g : w207321) (R : w682678 D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (w052118 g d e)) Γ A a Y, v930451 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), w261936 D U (R.pt false s.2.1) → D.v547096 U N v →
    (N : ℝ) ≤ Real.exp Y → ¬ v721114 D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ w869194 R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      w932892 ((Y + K) ^ c) fun l => ∀ v', w046834 K c fun γ : Γ =>
        w293067 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * w293067 l v = v' * w293067 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (v089970 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      w932892 ((Y + K) ^ c) fun l => w046834 K c fun γ : Γ => Commute (w293067 l (R.ρ false (γ * T * γ⁻¹)).1.1) (w293067 l v) := by
  obtain ⟨c₁, w180622⟩ := w180622 D
  obtain ⟨c₂, w968166⟩ := w968166 D
  obtain ⟨c₃, fin⟩ := fin w395834 gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := en D
  obtain ⟨w319233, w902116⟩ := w902116 D c₀
  refine ⟨c₃ + (w319233 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN w942729 => ?_⟩
  have G := P.w113447 w002935
  have hY := P.two
  have ms := w672020 (R := R) P.w511153.1 hs
  have w597550 : ¬ Core (v153280 R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := w902116 g R Γ _ A a Y G hb
    refine w942729 (w920146 ?_ (en Γ _ _ A _ G.w002935 G.gen (hY.trans (w962675 hY w319233)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) w319233.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := w075585 hY
  have l1 := w962675 e0 c₁
  have w079641 := l1.trans (w962675 (e0.trans l1) c₁)
  have w166225 := w079641.trans (w962675 (e0.trans w079641) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((w180622 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have w236842 := fun j (γ : D.w499190 3) q n => ((sz _ (m0 j) _ (w893910 γ (m0 j)) q _ w079641 n).2 _ γ.2 rfl).imp (w118237 · (up w079641))
    (w118237 · (up w079641))
  have s0 : w681938 (v153280 R Γ false) A _ := fun γ m => w236842 false _ (P.eq γ m false) (hb.trans w079641)
  obtain ⟨r1, r2⟩ := w968166 Γ _ _ A _ G.w002935 G.gen (e0.trans w166225) _ ms U N v (L.w115923 ha.1) hp (hN.trans w166225) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (w319233 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b w841755 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : w681938 (v153280 R Γ true) A _ := fun γ m => w236842 true _ (P.eq γ m true) ((sz _ (w841755.2 true) _ (m0 true) (w203570 (q true)) _ l1
      ((sz _ (m0 false) _ (w841755.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, w456038, w475049, w303567⟩ := (r1 s1 ⟨b, w841755⟩ ne).resolve_left w597550
    exact w932892.mono w (fun l k v' => w785669 (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (w303567 l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.w002935.four true) (G.w002935.four false) hY (e0.trans w166225) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans w166225)) s1 s0 w456038 w475049)
  · have w067630 := (w236842 false _ q (hb.trans w079641)).1
    obtain ⟨m, w456038, w475049, w303567⟩ := (r2 T w067630 ne).resolve_left w597550
    exact w932892.mono w (fun l k => w785669 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (w303567 l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.w002935.four false) (G.w002935.four false) hY (e0.trans w166225) w067630 s0 s0 w456038 w475049)

theorem w010760 : w120669 := by
  intro _ _ _ w258432 bp ind us w590905 w059037 w180622 w905648 w002935 gp w395834 w314679 w968166 en ch w902116 D c₀ d _
  obtain ⟨c1, h1⟩ := w535883 w258432 bp ind us w590905 w059037 w905648 ch D c₀
  obtain ⟨c2, h2⟩ := v122109 w180622 w002935 gp w395834 w968166 en w902116 D c₀
  obtain ⟨_, w314679⟩ := w314679 D
  refine ⟨(c1 + 2) * c2 + 2, fun g R e _ X h S Γ hX a1 a2 a3 w560602 w531508 w142267 a7 => ?_⟩
  obtain ⟨r, y, n, β, w443008, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 w560602 w531508 w142267 a7
  refine ⟨r, y, n, β, w443008, T, hP, fun s hs U N v K κ w747348 w583709 w462446 => or_iff_not_imp_left.2 fun w387345 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w537358 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ w537358 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ w537358 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.v481252 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (w132677 α w747348)
    ((w314679 U _ N v (L.w115923 w747348.1) w583709).2.2 _ α.2) (w462446.trans (Real.exp_le_exp.2 hXY)) fun k => w387345 (w920146 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (w303234 α.1 (R.pt false s.2.1) ▸ w854929 α⁻¹ k))
  have w779527 : ∀ i z, v089970 (α * (κ i)⁻¹).1 (v089970 (κ i).1 z) = v089970 α.1 z := fun i z => (w963817 _ _ _).trans (congrArg _ (w303234 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, w932892 ((X ^ c1 + K) ^ c2) fun l => (∃ b, w977758 D (fun u => R.pt false (β i u).1) b ∧
      w977758 D (fun u => R.pt true (β i u).1) (v089970 (κ i).1 b)) → R.pt true s.2.1 ≠ v089970 (κ i).1 (R.pt false s.2.1) →
      ∀ v', w046834 K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (w293067 l v) v' (κ i) (T i) γ true := fun i => by
    refine w932892.v817128 p0 fun ⟨b, l1, w079641⟩ => w932892.v817128 p0 fun ne => w932892.mono le_rfl (fun l k v' => ?_)
      ((H i).1 (v089970 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine w785669 (fun γ q => ?_) cc (k (w293067 l (α * (κ i)⁻¹).1.1 * v' * w293067 l (α * (κ i)⁻¹).1⁻¹.1))
      have := w127714 l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have w130284 : ∀ γ : D.w499190 3, Continuous (v089970 γ.1) := fun γ => (L.w656176 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => v089970 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.w059037 i).2 (t * I) (by simpa [v017302] using ht), rfl⟩), fun _ => w893910 α l1.1⟩
      cases j
      · exact ((w130284 α).tendsto _).comp l1.2
      · have := ((w130284 (α * (κ i)⁻¹)).tendsto _).comp w079641.2
        rw [w779527] at this
        exact this
    · rintro (_ | _)
      · exact w829259 α ((hE i false).2 b l1)
      · have := w829259 (α * (κ i)⁻¹) ((hE i true).2 _ w079641)
        rw [w779527] at this
        exact this
    · exact (w303234 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (w779527 i _).symm)).trans (w303234 _ _))
  have A2 : ∀ i, w932892 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', w046834 K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (w293067 l v) v' (κ i) (T i) γ false := fun i => by
    refine w932892.v817128 p0 fun ne => w932892.mono le_rfl (fun l k _ => w785669 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (w382307 α _ _)).mpr (w829259 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := w127714 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← w305434 l α.1.1, ← w305434 l (α.1.1 * v)] at this
    exact this
  refine w932892.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (w226910 _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring

end w581521.w399875.w497977
