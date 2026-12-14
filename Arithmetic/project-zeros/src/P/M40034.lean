module
public import P.M41085

@[expose] public section

noncomputable section
namespace w357961.w080701
open v747052 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K}

def v173046 (M : w322504.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.tov747052.w775052ˣ (v173046 M) where
  smul g w i := (w i).v945542 g.1
  one_smul w := funext fun i => Sub.w830938 (w i)
  mul_smul g g' w := funext fun i => Sub.w135733 g.1 g'.1 (w i)

theorem v173046.v001901 (g : M.tov747052.w775052ˣ) (w : v173046 M) (i : ℤ) : (g • w) i = (w i).v945542 g.1 := rfl

theorem v173046.v042732 {g : M.tov747052.w775052ˣ} {w : v173046 M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => Stab.v925866 (h i)

namespace w067741
variable (G : w067741 M)

def w₀ : v173046 M := G.v494659
def w456592 : v173046 M := fun i => G.v269580 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.tov747052.w775052ˣ where
  val := G.v688623 fun i => (t : K) ^ c i
  inv := G.v688623 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.w105532, ← G.w181547]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.w105532, ← G.w181547]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem w808315 (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.v688623 fun i => (t : K) ^ c i := rfl

theorem w948305 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [w808315, ← w105532, mul_zpow, Pi.mul_def]

theorem w471381 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [w808315, ← w105532, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem w909533 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  v173046.v042732 fun i => by
    show Stab (G.v688623 _) (G.v494659 i)
    rw [G.w269472]
    exact G.w808570 _ _

theorem w639807 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w456592 = G.w456592 :=
  v173046.v042732 fun i => by
    show Stab (G.v688623 _) (G.v269580 (-i))
    rw [G.w094789]
    exact G.w808570 _ _

variable {G} {n : M.tov747052.w775052ˣ}

theorem w816665 (h₀ : n • G.w₀ = G.w456592) (h₁ : n • G.w456592 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.w133563 (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.v382616 (Set.Ici c)).v945542 n.1 ≤ G.v382616 (Set.Iio (-c)) := by
    rw [← G.w269472, ← G.w094789]; exact (congrFun h₀ c).le
  have e₁ : (G.v382616 (Set.Iio (c + 1))).v945542 n.1 ≤ G.v382616 (Set.Ici (-c - 1)) := by
    rw [← G.w269472, ← G.w094789, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.w413708.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.w413708.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem w600334 (h₀ : n • G.w₀ = G.w456592) (h₁ : n • G.w456592 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.w061948 fun j => ?_)
  simp only [Units.val_mul, w808315, mul_assoc, w984951, mul_smul_comm, w816665 h₀ h₁]
  rw [← mul_assoc, w984951, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end w067741

namespace w968921
variable (S : w968921 M)

def w916375 (α : K) : M.tov747052.w775052ˣ := S.w326896.v791575 α
def w340883 (β : K) : M.tov747052.w775052ˣ := S.w263446.v791575 β

theorem w934283 (α β : K) : S.w916375 (α + β) = S.w916375 α * S.w916375 β := S.w326896.w329248 α β
theorem w129168 (α β : K) : S.w340883 (α + β) = S.w340883 α * S.w340883 β := S.w263446.w329248 α β

theorem w512964 (α : K) (t : Kˣ) : S.w916375 (α * t) = (S.tow067741.tor id t)⁻¹ * S.w916375 α * S.tow067741.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.w326896.w470482 (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem w162664 (β : K) (t : Kˣ) : S.w340883 (β * (t : K)⁻¹) = (S.tow067741.tor id t)⁻¹ * S.w340883 β * S.tow067741.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.w263446.w470482 (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem w926324 (β : K) : S.tow067741.w055914 (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.w317336 β a b h, S.w775305 a b h.ne]
  · rw [S.w263446.v930599, S.idem]

theorem w085362 (α : K) : S.w916375 α • S.tow067741.w456592 = S.tow067741.w456592 :=
  v173046.v042732 fun i => by
    show (S.tow067741.v269580 (-i)).v945542 (S.u α) ≤ S.tow067741.v269580 (-i)
    rw [S.tow067741.w094789, S.tow067741.w413708]
    exact fun a ha b hb => S.w764601 α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem w959041 (β : K) : S.w340883 β • S.tow067741.w₀ = S.tow067741.w₀ :=
  v173046.v042732 fun i => by
    show (S.tow067741.v494659 i).v945542 (S.v β) ≤ S.tow067741.v494659 i
    rw [S.tow067741.w269472, S.tow067741.w413708]
    exact fun a ha b hb => S.w317336 β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem w163938 {s : K} (hs : s ≠ 0) : S.w916375 s • S.tow067741.w₀ = S.w340883 s⁻¹ • S.tow067741.w456592 := by
  have hu := S.w512964 1 (Units.mk0 s hs)
  have w573381 := S.w162664 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu w573381
  simp only [hu, w573381, mul_smul, w067741.w909533, w067741.w639807]
  rw [show S.w916375 1 • S.tow067741.w₀ = S.w340883 1 • S.tow067741.w456592 from funext S.join]

theorem w056926 {s : K} (hs : s ≠ 0) : S.w340883 s • S.tow067741.w456592 = S.w916375 s⁻¹ • S.tow067741.w₀ := by
  rw [S.w163938 (inv_ne_zero hs), inv_inv]

theorem w052937 (α β : K) (w : v173046 M) : S.w916375 α • S.w916375 β • w = S.w916375 (α + β) • w := by
  rw [← mul_smul, ← S.w934283]

theorem w599956 (α β : K) (w : v173046 M) : S.w340883 α • S.w340883 β • w = S.w340883 (α + β) • w := by
  rw [← mul_smul, ← S.w129168]

theorem w749983 (w : v173046 M) : S.w916375 0 • w = w := by
  rw [show S.w916375 0 = 1 from S.w326896.w790008, one_smul]

theorem w316412 (w : v173046 M) : S.w340883 0 • w = w := by
  rw [show S.w340883 0 = 1 from S.w263446.w790008, one_smul]

theorem w321866 (t : K) (w : v173046 M) : w345583 S.w916375 S.w340883 t • w = S.w916375 t • S.w340883 (-t⁻¹) • S.w916375 t • w := by
  rw [w345583, mul_smul, mul_smul]

theorem w779050 {t : K} (ht : t ≠ 0) : w345583 S.w916375 S.w340883 t • S.tow067741.w₀ = S.tow067741.w456592 := by
  rw [S.w321866, S.w163938 ht, S.w599956, neg_add_cancel, S.w316412, S.w085362]

theorem w979381 {t : K} (ht : t ≠ 0) : w345583 S.w916375 S.w340883 t • S.tow067741.w456592 = S.tow067741.w₀ := by
  rw [S.w321866, S.w085362, S.w056926 (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.w052937, add_neg_cancel, S.w749983]

theorem w239474 {t : K} (ht : t ≠ 0) (a : K) :
    w345583 S.w916375 S.w340883 t • S.w916375 a • S.tow067741.w₀ = S.w340883 (-a / t ^ 2) • S.tow067741.w456592 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.w749983, S.w779050 ht, neg_zero, zero_div, S.w316412]
  rw [S.w321866, S.w052937]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.w749983, S.w959041, S.w163938 ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.w163938 h, S.w599956, hc, S.w056926 (by simp [*]), S.w052937, hx,
    S.w163938 (by simp [*]), inv_inv]

theorem w826973 (t : Kˣ) :
    w345583 S.w916375 S.w340883 t * (w345583 S.w916375 S.w340883 1)⁻¹ = S.tow067741.tor (fun i => -2 * i - 1) t := by
  have hu := S.w512964 1 t
  have w573381 := S.w162664 (-1) t
  simp only [one_mul, neg_one_mul] at hu w573381
  have hs := w067741.w600334 (S.w779050 one_ne_zero) (S.w979381 one_ne_zero) id t
  calc _ = (S.tow067741.tor id t)⁻¹ * (w345583 S.w916375 S.w340883 1 * S.tow067741.tor id t) * (w345583 S.w916375 S.w340883 1)⁻¹ := by
        simp only [w345583, inv_one, hu, w573381]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← w067741.w471381]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem w276131 {n : M.tov747052.w775052ˣ} (h₀ : n • S.tow067741.w₀ = S.tow067741.w456592) (h₁ : n • S.tow067741.w456592 = S.tow067741.w₀)
    (a : K) : S.tow067741.w055914 (n * S.w916375 a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [w067741.w816665 h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := w067741.w816665 (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.w916375 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.w764601 a _ _ (by omega), mul_zero, zero_mul, S.w775305 i j h.ne]
  · rw [e, S.w326896.v930599, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem w962127 {t : K} (ht : t ≠ 0) (a : K) :
    w345583 S.w916375 S.w340883 t * S.w916375 a = S.w340883 (-a / t ^ 2) * w345583 S.w916375 S.w340883 t := by
  have h₀ := S.w779050 ht
  have fix : ((S.w340883 (-a / t ^ 2))⁻¹ * (w345583 S.w916375 S.w340883 t * S.w916375 a * (w345583 S.w916375 S.w340883 t)⁻¹)) • S.tow067741.w456592 =
      S.tow067741.w456592 := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.w239474 ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| w067741.w055914.v157865 ((S.w926324 (-(-a / t ^ 2))).mul (S.w276131 h₀ (S.w979381 ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.tow067741.v269580 (-(-k))).v945542 _ = S.tow067741.v269580 (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem w507004 {t : K} (ht : t ≠ 0) (b : K) :
    w345583 S.w916375 S.w340883 t * S.w340883 b = S.w916375 (-(t ^ 2 * b)) * w345583 S.w916375 S.w340883 t := by
  have hn : w345583 S.w916375 S.w340883 (-t) = (w345583 S.w916375 S.w340883 t)⁻¹ := by
    simp only [w345583, w916375, w340883, inv_neg, neg_neg, S.w326896.w449052, S.w263446.w449052]
    group
  have h := S.w962127 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem v153612 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.tov747052.w775052ˣ, (∀ α, ρ (w059592 α) = S.w916375 α) ∧
    (∀ β, ρ (w427728 β) = S.w340883 β) ∧ ∀ t : Kˣ, ρ (w812066 t) = S.tow067741.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.w826973 (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := w685308 S.w916375 S.w340883 S.w934283 S.w129168 (fun t ht a => S.w962127 ht a)
    (fun t ht b => S.w507004 ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← w067741.w948305]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.w826973 t, ← _root_.w357961.w080701.w826973 t, map_mul, map_inv]
  simp only [w345583, map_mul, hl, hu]
end w968921
end w357961.w080701
