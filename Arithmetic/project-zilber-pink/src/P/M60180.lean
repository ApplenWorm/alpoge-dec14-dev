import P.M03795
import P.M70462
import P.M89270
import P.M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121.H
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
open W (v441415 w243048)
open w810138 (w499241 w814753)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {κ κ' : Type} {β β' : ℝ}
theorem w360807 {f : ℕ → ℕ} {e : ℕ} (h : ∀ W, 2 ≤ W → f W ≤ W ^ e) : ∃ a, a = e ∧ ∀ W, 2 ≤ W → f W ≤ W ^ a := ⟨e, rfl, h⟩
theorem w443186 {W x y i j : ℕ} (w : 2 ≤ W) (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x + y ≤ W ^ (i + j + 1) := by
  have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
  have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
  have := Nat.mul_le_mul_left (W ^ (i + j)) w
  rw [pow_succ]; omega
theorem w150809 {W x y i j : ℕ} (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x * y ≤ W ^ (i + j) := (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
theorem w820964 {W x i c : ℕ} (a : x ≤ W ^ i) : x ^ c ≤ W ^ (i * c) := (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
theorem w296724 {W c : ℕ} (w : 2 ≤ W) : c ≤ W ^ c := (Nat.lt_pow_self w).le
theorem w670408 (W : ℕ) : W ≤ W ^ 1 := (pow_one W).ge
set_option maxHeartbeats 800000 in
theorem w594294 (w079641 : w810138.v972529) (w924829 : F.w311857) (mu : w179089) (up : w705102) (w791763 : w859029) (fg : w541723) (w845117 : w902960) (w345994 : w416958) (w606759 : w581521.w643685.w060332) (re : w581521.w643685.w077852) :
    w581521.w643685.w899377 := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, w066881, w791763⟩ := mu g, w791763 g
  refine ⟨_, Nat.mul_pos m1 w066881, fun M M0 d q p b c₁ _ w841755 D₀ y₀ t₀ C n => ?_⟩
  obtain ⟨cr, hr⟩ := w399838.w930260.w908866 re n
  obtain ⟨⟨w144888, up⟩, c₂, w845117⟩ := up n g q, w845117 D₀ C.w996675.1 n
  obtain ⟨⟨cs, _, -, w345994⟩, cc, _, -, w606759⟩ := w345994 D₀ y₀ t₀ C n, w606759 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, w178904, p1⟩ := w360807 (f := fun W => W * (W + 6 * M ^ 2) ^ w144888) fun W w => w150809 (w670408 W) (w820964 (w443186 w (w670408 W) (w296724 w)))
  have := w399838.w930260.w588642.eq w178904
  obtain ⟨a₂, w899551, p2⟩ := w360807 (f := fun W => W ^ c₂ * W ^ a₁ * p ^ n) fun W w => w150809 (w150809 le_rfl le_rfl) (w820964 (w296724 w))
  have := w399838.w930260.w588642.eq w899551
  obtain ⟨a₃, w152773, w042049⟩ := w360807 (f := fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs) fun W w => w443186 w (w820964 (w443186 w (w150809 (w296724 w) (w670408 W)) (w150809 (w296724 w) (w670408 W)))) (w820964 (w443186 w (w443186 w (w670408 W) le_rfl) (w443186 w (w820964 (w443186 w (w150809 (w296724 w) (w670408 W)) (w150809 (w296724 w) (w670408 W)))) (w150809 (w296724 w) (w820964 (w443186 w le_rfl (w670408 W)))))))
  have := w399838.w930260.w588642.eq w152773
  obtain ⟨a₄, w410170, w182631⟩ := w360807 (f := fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁) fun W w => w150809 (w670408 W) (w820964 (w443186 w (w443186 w (w670408 W) le_rfl) (w820964 le_rfl)))
  have := w399838.w930260.w588642.eq w410170
  obtain ⟨a₅, w084020, w682313⟩ := w360807 (f := fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc)) fun W w => w150809 (w670408 W) (w443186 w le_rfl (w820964 (w443186 w (w443186 w le_rfl le_rfl) (w296724 w))))
  have := w399838.w930260.w588642.eq w084020
  obtain ⟨a₆, w457244, w734003⟩ := w360807 (f := fun W => (W ^ a₂ + W + Fintype.card (w810138.w529675 g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n) fun W w => w443186 w (w443186 w (w820964 (w443186 w (w443186 w (w443186 w le_rfl (w670408 W)) (w296724 w)) le_rfl)) (w150809 (w670408 W) le_rfl)) (w150809 le_rfl le_rfl)
  have := w399838.w930260.w588642.eq w457244
  beta_reduce at p1 p2 w042049 w182631 w682313 w734003
  have := w399838.w930260.w588642.w309973 (show Fintype.card (w810138.w529675 g M) ≤ M ^ (g + g) by simp)
  refine ⟨a₆, (), trivial, fun D ι B t s hn w910061 E r τ 𝒥 Γ k w321856 w456816 L fr bs => ?_⟩
  obtain ⟨w747348, w583709⟩ := w791763 M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s w321856 w456816
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s w910061.2.2.2.2.1 w321856 rfl (6 * M ^ 2) (by positivity)
  have w884772 : ∀ i, w380327 D (Γ ⊓ Γ₁) 1 (p * 1) (w514042 D τ M b 𝒥 · i) := fun i => w484330.2 ⟨by
      have := w747348 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := w321856.w481399
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := v477196 w079641 st _ (sg y (w372331.2 m)).1
    have := w456816.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (w372331.2 m)
    rw [w514042, w514042, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, w841755 δ σ _ (sg y (w372331.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold v514832 at fr
  unfold w328365 at bs ⊢
  generalize w514042 D τ M b 𝒥 = θ at w583709 w884772 fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have w926680 : 2 ≤ W := by omega
  have L₂ : w816164 D (Γ ⊓ Γ₁) (W ^ a₁) := (w518823 L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W w926680))⟩
  have ir := w403806 w924829 D
  have en := w221502.trans hn
  have w085608 : ∀ T y, w467740 D T y → v413262 ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [w964983.P.v834731] at this
    exact w307819 this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, w467740 D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (w085608 T y x).1))
  have fin : ∀ {m} (φ : w295602 D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, w134706 β (l * θ y i)) → ∀ j,
      w134706 (((W ^ a₂ + W + Fintype.card (w810138.w529675 g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, w039537 1 y = y → w467740 D T y →
      v413262 ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, w702372, l1⟩ := w085608 T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (w810138.w529675 g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (w734003 V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k w702372, fun o => w643685.P.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [w643685.P.mono (mul_pow l _ k ▸ w643685.P.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have w130284 := @w220534 D _ ir L₂.1 (w219665 L₂.1 fun j f => w845117 D ι B _ _ 0 j f s hn w910061 L₂).1
    rw [z]
    by_cases v : ∃ T y, w467740 D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => w484330.2 ⟨one_mem (w902096 D), by simp⟩, fun f h =>
        (w130284 (w716304 h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := w130284 (z ▸ w101201 w884772 (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => w484330.2 ⟨(w902096 D).algebraMap_mem c, by simp⟩, fun f h =>
      (w130284 (w716304 h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact w643685.P.mono (w643685.P.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have w358612 := w042049 W w926680
  have w862949 : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (w182631 W w926680)
  have w190206 := fun x v => (one_mul _).ge.trans (w862949 1 x (by omega) v)
  have w293545 : ∀ j m (f : Fin m → w295602 D.n ℝ → ℂ), (∀ i, w380327 D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ v426578 D := fun j m f u v => (w845117 D ι B _ _ _ m f s hn w910061 L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (v426578 D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W w926680)))
  obtain ⟨m, φ, w, v, w617143, w020316, w209388, ⟨w574720, y₁, w223984, y2⟩, w251368⟩ := w606759 D ι B t s hn w910061 E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact w643685.P.mono w643685.P.v122109 (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, w066881, w894543⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (w190206 _ (by omega))), w066881, fun y e x => ⟨n0 _ y x, w307819 (w894543 _ y e x)
        (by norm_cast; exact w190206 _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (w507632 (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => w643685.P.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact w862949 _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ w643685.P.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (w134706 _) (show (σ * (D.w825404 (v930430 D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.w825404 (v930430 D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (w643685.P.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear w606759 fr bs w841755 mu w791763 up u w747348 w456816 w321856 w845117 w862949 p1 p2 w042049 w182631 w079641 L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ w884772 i) fun j f h => w583709 _ 1 j f ⟨le_rfl, by simp⟩ (w484330.2 h)
  obtain ⟨w930378, c1, w145714⟩ := hr (v426578 D) (by omega)
  choose e e0 _ e1 using fun j => by
    have w592866 : ∀ o : Option (w810138.w529675 g M), w380327 D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [w716304 (w020316.1 j) inf_le_left, w884772 i]
    exact w145714 _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) k.succ_pos (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (w101201 w592866 u).1.1 (w101201 w592866 u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => w293545 i _ _ fun a => w101201 w592866 (u a),
      {y | (∃ l, w925012 D (W ^ a₃) (t 0) l ∧ w039537 l y = y) ∧ w467740 D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, w560602⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, w575353, r1⟩ := w251368 l y a1 a2 a3 w560602,
          w307819 (w085608 _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact w190206 _ (by omega)) (w085608 _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (w682313 W w926680)
        refine ⟨_, mul_ne_zero w575353 (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert w643685.P.mono (w643685.P.mul (w643685.P.pow (r1 (i₀ y)) (k + 1)) (w643685.P.mul (w643685.P.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert w643685.P.mono (w643685.P.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ w574720.1.1 (w101201 w592866 u).1.1 (w345994 D ι B t s hn w910061 E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans w358612))
        ⟨w671595 w574720.1 (w101201 w592866 u).1, fun γ a x y c => (congrArg₂ (· * ·) (w574720.2 γ a.1 x y c) ((w101201 w592866 u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun w560602 => h y ⟨⟨l, a1, a2⟩, a3, w560602⟩))).resolve_left fun x => y2 (x y₁ w223984)⟩ g1 (g2 Γ B _ _ L (w020316.1 j))
  refine ⟨m, (w293545 _ _ _ (fun j => w716304 (w020316.1 j) inf_le_left) w617143).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (w734003 W w926680)),
    fun y j => e j * φ y j, ⟨fun j => w132465 (w020316.1 j) _, fun f h => (w020316.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => w643685.P.mono ((e1 j).2 y c l β h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end w581521.w569026.w725121.H
