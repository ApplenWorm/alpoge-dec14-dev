import P.M73946
import P.M16110

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w125949
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric w581521.w399875.w497977
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w226910)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.G (w785669 w075585)
open w175273 (w345746)

theorem w643140 {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, l.Prime → p l → p' l) : w932892 W p → w932892 W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l x (c l x y)⟩
theorem w521946 {W : ℝ} {p : ℕ → Prop} (k : ℕ) : w932892 W p → w932892 (W + k * k) fun l => k < l ∧ p l := fun ⟨N, a, b, c⟩ =>
  ⟨N * k.factorial, Nat.mul_pos a k.factorial_pos, by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul b (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg
      (by linarith [Real.add_one_le_exp (k : ℝ)]) k)) (by positivity) (by positivity),
    fun l x y => ⟨not_le.1 fun z => y ((x.dvd_factorial.2 z).mul_left _), c l x fun z => y (z.mul_right _)⟩⟩
theorem w292961 {n l m : ℕ} {G : Type} [Group G] {C : Set (w427199 n ℤ)} {w} (c : w ∈ C) (o : G → w427199 n ℤ) {P : w427199 n ℤ → Prop}
    (h : (∀ γ, Commute (w293067 l (o γ)) (w293067 l w)) → l ∣ m) (k : ∀ u, ((∀ γ, Commute (w293067 l (o γ)) (w293067 l u)) → l ∣ m) → P u) : w294945 C l P := by
  by_cases d : l ∣ m
  · exact .inl fun u => k u fun _ => d
  · exact .inr ⟨⨅ γ, LinearMap.eqLocus (LinearMap.mulLeft _ (w293067 l (o γ))) (LinearMap.mulRight _ (w293067 l (o γ))),
      ⟨w, c, fun z => d (h ((Submodule.mem_iInf _).1 z))⟩, fun u z => k u fun a => absurd ((Submodule.mem_iInf _).2 a) z⟩

theorem v122109 (w497427 : F.w973823) (w485162 : F.w814132) (w001567 : w660895) (w180622 : w231960) (w002935 : w328428) (gp : v508713) (w395834 : w864606) (w968166 : w377686) (w902116 : w641763) (D : w063846) (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (g : w207321) (R : w682678 D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (w052118 g d e)) Γ A a Y, v930451 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), w261936 D U (R.pt false s.2.1) → D.v547096 U N v →
    ¬ v721114 D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ w869194 R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      w932892 ((Y + K) ^ c) fun l => w294945 {w | w345746 D (R.pt false s.2.1) v w} l fun w => ∀ v', w046834 K c fun γ : Γ =>
        w293067 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * w293067 l w = v' * w293067 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (v089970 (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      w932892 ((Y + K) ^ c) fun l => w294945 {w | w345746 D (R.pt false s.2.1) v w} l fun w =>
        w046834 K c fun γ : Γ => Commute (w293067 l (R.ρ false (γ * T * γ⁻¹)).1.1) (w293067 l w) := by
  obtain ⟨c₁, w180622⟩ := w180622 D
  obtain ⟨c₂, w968166⟩ := w968166 D
  obtain ⟨c₃, fin⟩ := fin w395834 gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := w612966 w497427 w485162 w001567 D
  obtain ⟨w319233, w902116⟩ := w902116 D c₀
  refine ⟨c₃ + (w319233 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp w942729 => ?_⟩
  have G := P.w113447 w002935
  have hY := P.two
  have ms := w672020 (R := R) P.w511153.1 hs
  have w597550 : ¬ w230289 (w869194 R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := w902116 g R Γ _ A a Y G hb
    refine w942729 (w920146 ?_ (en _ _ (hY.trans (w962675 hY w319233)) _ ms τ hτ U N v U' N' ha hp k h1 h2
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
  obtain ⟨r1, r2⟩ := w968166 Γ _ _ A _ G.w002935 G.gen (e0.trans w166225) _ ms U N v (L.w115923 ha.1) hp s0 w597550
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (w319233 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b w841755 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : w681938 (v153280 R Γ true) A _ := fun γ m => w236842 true _ (P.eq γ m true) ((sz _ (w841755.2 true) _ (m0 true) (w203570 (q true)) _ l1
      ((sz _ (m0 false) _ (w841755.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, w450000, w456038, w475049, w303567⟩ := r1 s1 ⟨b, w841755⟩ ne
    refine w643140 w (fun l p k => w292961 (G := Γ) w450000 _ (w303567 l p) fun u z v' => w785669 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.w002935.four true) (G.w002935.four false) hY (e0.trans w166225) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans w166225)) s1 s0 w456038 w475049)
    obtain rfl : w293067 l u = v' := by simpa using a 1
    exact a
  · have w067630 := (w236842 false _ q (hb.trans w079641)).1
    obtain ⟨u, m, w450000, w456038, w475049, w303567⟩ := r2 T w067630 ne
    exact w643140 w (fun l p k => w292961 (G := Γ) w450000 _ (w303567 l p) fun u z => w785669 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.w002935.four false) (G.w002935.four false) hY (e0.trans w166225) w067630 s0 s0 w456038 w475049)

theorem _root_.w175273.R.w252031 (lv : F.w249175) (w497427 : F.w973823) (w485162 : F.w814132) (w001567 : w660895) (w258432 : v783488.w106873) (bp : w810138.w527224.w380002) (ind : w810138.w527224.w226838) (us : w607295)
    (w590905 : w813854) (w059037 : w459012) (w180622 : w231960) (un : w747509) (w905648 : w660163) (w002935 : w328428) (gp : v508713) (w395834 : w864606) (ch : w722121) (w902116 : w641763) : w175273.R.w807955 := by
  intro cg D c₀ d _
  obtain ⟨c1, h1⟩ := w535883 w258432 bp ind us w590905 w059037 w905648 ch D c₀
  obtain ⟨c2, h2⟩ := v122109 w497427 w485162 w001567 w180622 w002935 gp w395834 (w968166 lv w180622 un w395834 cg) w902116 D c₀
  refine ⟨(c1 + 2) * c2 + 5, fun g R e _ X h S Γ hX a1 a2 a3 w560602 w531508 w142267 a7 => ?_⟩
  obtain ⟨r, y, n, β, w443008, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 w560602 w531508 w142267 a7
  refine ⟨r, y, n, β, w443008, T, hP, fun s hs U N v K κ w747348 w583709 => or_iff_not_imp_left.2 fun w387345 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w537358 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ w537358 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ w537358 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.v481252 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (w132677 α w747348)
    (Ab.v345141 (v905798 α) w583709) fun k => w387345 (w920146 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (w303234 α.1 (R.pt false s.2.1) ▸ w854929 α⁻¹ k))
  have w779527 : ∀ i z, v089970 (α * (κ i)⁻¹).1 (v089970 (κ i).1 z) = v089970 α.1 z := fun i z => (w963817 _ _ _).trans (congrArg _ (w303234 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, w932892 ((X ^ c1 + K) ^ c2) fun l => (∃ b, w977758 D (fun u => R.pt false (β i u).1) b ∧
      w977758 D (fun u => R.pt true (β i u).1) (v089970 (κ i).1 b)) → R.pt true s.2.1 ≠ v089970 (κ i).1 (R.pt false s.2.1) →
      w294945 {w | w345746 D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', w046834 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (w293067 l w) v' (κ i) (T i) γ true := fun i => by
    refine w932892.v817128 p0 fun ⟨b, l1, w079641⟩ => w932892.v817128 p0 fun ne => w932892.mono le_rfl (fun l => w689606 α fun w k v' => ?_)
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
  have A2 : ∀ i, w932892 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → w294945 {w | w345746 D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', w046834 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (w293067 l w) v' (κ i) (T i) γ false := fun i => by
    refine w932892.v817128 p0 fun ne => w932892.mono le_rfl (fun l => w689606 α fun w k _ => w785669 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (w382307 α _ _)).mpr (w829259 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := w127714 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← w305434 l α.1.1, ← w305434 l (α.1.1 * w)] at this
    exact this
  refine w643140 ?_ (fun l p k => ?_) (w521946 (n + n) (w226910 _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ w537358 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have w694113 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) w537358))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := v207764 (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => w616158 fun a => w616158 ((k.2 i).1 a), fun i => w616158 (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩

end w581521.w399875.w125949
