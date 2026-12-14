import P.M56040

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w205455 w175273.w892357 MvPolynomial
open w228282 (co w833695 w247873)
open w299695 (E Le w524132 v791119 w718892)
open w399838.B (w276613)
open w581521.w964983 (v376252 v930430)

theorem w022064 {X C : ℝ} {a : ℕ} (a0 : a ≠ 0) (h : X ^ a ≤ C) : X ≤ max 1 C :=
  (le_total X 1).elim le_max_of_le_left fun c => le_max_of_le_right ((le_self_pow₀ c a0).trans h)
theorem w998071 {ψ p η J X Y d γ C C₁ C₂ : ℝ} {m N q j a : ℕ} (w155750 : 0 ≤ ψ) (p0 : 0 ≤ p) (w512593 : 0 ≤ η) (w847787 : 0 ≤ J) (d0 : 0 ≤ d) (w331914 : 0 ≤ γ)
    (a0 : a ≠ 0) (e : q * m = j * N) (h : ψ ≤ C * X * Y) (h₁ : (p * X) ^ 4 * d ^ (2 * m) ≤ C₁)
    (h₂ : (η * Y) ^ (2 * a) * (J ^ 2 * γ ^ j) ^ (a * N) ≤ C₂) :
    (ψ * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m ≤ C ^ 2 * (max 1 C₁ * max 1 C₂) :=
  calc _ ≤ (C * X * Y * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m := by gcongr
    _ = C ^ 2 * (((p * X) ^ 2 * d ^ m) * ((η * Y) ^ 2 * (J ^ 2 * γ ^ j) ^ N)) := by
      rw [mul_pow d, ← pow_mul γ, e, mul_pow (J ^ 2), ← pow_mul γ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (w022064 two_ne_zero (le_of_eq_of_le (by ring) h₁))
      (w022064 a0 (le_of_eq_of_le (by rw [mul_pow (_ ^ 2) (_ ^ N), ← pow_mul, ← pow_mul _ N, mul_comm N]) h₂)) (by positivity)
      (zero_le_one.trans (le_max_left _ _))) (sq_nonneg C)
theorem nz {C x y : ℝ} {k : ℕ} (w450000 : k ≠ 0) (h : 1 ≤ C * (x ^ k * y)) : x ≠ 0 ∧ y ≠ 0 :=
  have : x ^ k * y ≠ 0 := right_ne_zero_of_mul (one_pos.trans_le h).ne'
  ⟨ne_zero_pow w450000 (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem w823946 (a : w481439) (x : w037870) (w109143 : w781405) (w962180 : w876214) : w026459 := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 w128421 ab₁ ab₂ w555825 sr fs sc lw δ P ⟨⟨k, w506623, hP⟩, -⟩
  obtain ⟨q, s, w962180⟩ := w962180 n D μ₀ h₀ g r B 𝔲 e
  refine w425964 (D := D.v906890) (fun _ => And.left) fun μ₁ m₁ c₁ => ?_
  replace m₁ : μ₁ ∈ v202846 D μ₀ := m₁
  obtain ⟨a0, w308026, w271445, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.w499379.1, sc.w499379.2.1, w962180.le.1⟩
  obtain ⟨U, w597595, w647341, hU⟩ := fs.w013419 _ (v749107 e m₁).1
  obtain ⟨k', w091031, h, hh, h0, hH⟩ := sc.w013419 _ (v749107 e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (v749107 e m₁).1).1)
  obtain ⟨w870404, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (v749107 e m₁).2.1).1)
  have d0 : ∀ μ ∈ v202846 D μ₀, 0 < w492105 (e.σ μ).1 := fun μ m => (v749107 e m).1.2.2.det_pos
  have w586492 : ∀ μ ∈ v202846 D μ₀, 0 < v376252 B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow w271445.ne' (right_ne_zero_of_mul (z₂ _ (v749107 e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + k ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ w271445).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + k ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ w308026)))
  let T := w193074 D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (v498322 e (w228282.v821038 c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, w276613 l b (w228282.v821038 c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [w228282.v821038], by simp [w228282.v821038]⟩, .v952775⟩, .v947633 _ .v122109]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .v570375 ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(w435763 w109143 h₀ e a x M c).ho, (w435763 w109143 h₀ e a x M c).w899098⟩, w094685 fun i => w276613.v791119 (k := 0) (j := 50) w128421 ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [v498322, div_eq_mul_inv]
    exact .mul (.v480196 (.v078602 w128421 cr fun p => .mul (v p) (.v078602 w128421 cr fun p' => .mul (.v570375 (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, w399838.B.w583580.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .v952775⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨w694096 a x w109143 h₀ e (sc.w499379.2.2.2 c), w190203 _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : v498322 e (w228282.v821038 none) = 0 := funext fun _ => by simp [v498322, show w228282.v821038 (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (w193074.v454453 (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (w193074.v078602 (w190203 _ 0) h.support fun β m => by simpa using w193074.w780666 T₂ hh m)
  obtain ⟨S, ψ, p, eq⟩ := w193074.v892529 (fun c : _ × κ => (T₁ c.1).mul (T₂ c.2)) hP (((T₁ c₀).pow i₁).mul ((T₂ w870404).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero] at p
  have w513829 : B.D.w750543 fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.w499379.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose! f f₁ f₂ using fun c (m : c ∈ S) => w676138 a w109143 h₀ e w962180 lw (a₁ * (j * (δ + b))) (((p c m).mul T₃).w552813.mul (w694096 a x w109143 h₀ e w513829))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (v749107 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (v749107 e m').2.1
      have y₁ : (e.σ μ).1 = w810138.v089970 β.1 (e.σ μ').1 := by rw [y, v481252]
      have y₂ : (e.σ μ).2 = v089970 δ' (e.σ μ').2 := by rw [y, v481252]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c m).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show k + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show k + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c m).w236842
      obtain ⟨C₁, b₁⟩ := hU (k + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (k + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (w998071 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (w586492 μ m).le w308026.ne' (by ring) (hC μ) (b₁ _ (v749107 e m).1 y) (b₂ _ (v749107 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (w586492 μ m) q)
  have w236842 := w128421.mono (le_add_self : b ≤ δ + b)
  have w156992 : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .v570375 (w718892 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (w156992 ab₁) (.mul (w156992 w555825) (.v570375 (w718892 1 le_rfl)))
  have w247127 : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .v570375 (w299695.w689939 1 le_add_self)
  refine ⟨fun μ => (∑ c ∈ S, ψ c μ) * ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)),
    ⟨_, v791119 w236842 (.mul (.v558824 w962180.le.2 (.add (w156992 sr.2.1) .v952775)) m1.mono), S, f, fun c m => ⟨fun i => ?_, w433380 (by simpa only [add_zero] using f₁ c m),
      fun _ _ y z => by rw [show y = 0 from z, dotProduct_zero, dotProduct_zero]⟩, fun μ F c => ?_⟩, ?_, fun ν m => ?_⟩
  · obtain ⟨z, y, w⟩ := (p c m).ht i
    exact w399838.B.w583580.2 ⟨z, _, y.trans (v791119 w236842 (.mul (.v558824 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .v952775 m1.mono)) (.mul w247127 w247127.v576702))),
      Nat.factorial_pos _, v791119 w236842 w247127.v576702, w⟩
  · rw [Finset.sum_congr rfl fun y m => f₂ y m μ F c, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (w962180.ne μ F c))]
  · exact mul_ne_zero (mul_ne_zero ((eq μ₁).trans_ne (mul_ne_zero (fun z => c₁ ⟨m₁, z⟩) (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀'))))
      (mul_ne_zero w647341 h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (v749107 e m₁).2.1).2))))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((eq ν).trans (mul_eq_zero_of_left m.2 _)) _) _

end w837530.v821721
