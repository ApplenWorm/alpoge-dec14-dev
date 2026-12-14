import P.M86570
import P.M60607
import P.M04686
import P.M55648
import P.M47078
import P.M82021

namespace w595962.v240081

open w242173.K w123946 MvPolynomial

namespace w165404

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem w813287 {F : V (Fin g) → ℂ} (h : w463289 X.Ω X.lattice q F) :
    w884518 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : w811617 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ w829584 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • w502884 l = v382633 (2 • k • m) := by
    ext <;> simp [v382633, w502884, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem w368786 (h : ∀ l, w463289 X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : w463289 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(w884518.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => w813287 (h l))
    fun d hd => ?_).w499379, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (v382633 l) a) • (ψ · (a + v382633 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, w310208 hQ, v159054, ← zpow_natCast, ← w368857]
    push_cast
    rw [mul_assoc]

theorem w305470 {F : V (Fin g) → ℂ} (h : w463289 X.Ω X.lattice q F) :
    ∀ n : ℕ, w463289 X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (w305470 h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem w190085 {r : ℕ} {a : V (Fin g)} (w654577 : X.w141148 r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : w463289 X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := w305470 h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (w654577 _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem w410223 {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, w463289 X.Ω X.lattice (N ^ 2) (w871485 N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (w654577 : X.w141148 r a) :
    w304857 N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : w529675 (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (w310208 hQ 0 z).symm
    rw [e, ← e (v779970 N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have w246276 : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := w190085 w654577 r₀ (w368786 hX hQ) w246276 fun j => by
    have e : (w871485 N X.Ω · (j • a)) = v779970 N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [w871485, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (w871485 N X.Ω · ((N : ℝ)⁻¹ • x)) = v779970 N X.Ω x := by
    funext b
    simp only [w871485, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem w909694 (un : w436331) (w484899 : w379968) {a : V (Fin g)} (fa : X.w847327 a) (j : ℕ) :
    X.w847327 (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [w487470] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((w484899 _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem w990904 (un : w436331) (w484899 : w379968) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, w463289 X.Ω X.lattice (N ^ 2) (w871485 N X.Ω l)) (ne : ∀ x, ∃ b, w871485 N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (w654577 : X.w141148 r a) (σ : Γ) (fa : X.w847327 a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (w871485 N X.Ω · (j • a)) = κ • (w871485 N X.Ω · (j • a))) :
    X.w746031 σ (w871485 N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => w544855.w863404 σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * w871485 N X.Ω b' - F' b' * w871485 N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, w568087, hκ⟩ := w909694 un w484899 fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * w871485 N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ w568087 ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * w871485 N X.Ω b' x = F' b' x * w871485 N X.Ω b x := by
    have form : w463289 X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * w871485 N X.Ω b' - F' b' * w871485 N X.Ω b) :=
      (w168773 X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (w813287 form).w977400 X.w499241 (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (w190085 w654577 r₀ form hr all) x)
  obtain ⟨t, ht⟩ := w884518.v403105 X.w499241 (by positivity) (fun b => w813287 (hX b))
    (fun b => w813287 (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end w165404

open w165404 in
theorem w983822 : w436331 → w956239 → w379968 → w165404 := by
  intro un w384715 w484899 g k Γ X r N n a N₀ hN r₀ hr w654577
  have lv := w384715 g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨w410223 lv.1.form N₀ r₀ hr w654577, fun σ fa hσ => w990904 un w484899 lv.1.form lv.2.1 N₀ hN r₀ ?_ w654577 σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end w595962.v240081
