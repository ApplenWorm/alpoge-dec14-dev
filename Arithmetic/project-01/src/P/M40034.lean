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
  funext fun i => (h i).v925866

namespace w067741
variable (G : w067741 M)

def w₀ : v173046 M := G.v494659
def w456592 : v173046 M := fun i => G.v269580 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.tov747052.w775052ˣ where
  val := G.v688623 fun i => (t : K) ^ c i
  inv := G.v688623 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.w105532, ← G.w181547]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.w105532, ← G.w181547]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem w808315 (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.v688623 fun i => (t : K) ^ c i := rfl

theorem w948305 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, w808315, w808315, w808315, ← G.w105532]
  congr 1
  funext i
  simp [mul_zpow]

theorem w471381 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, w808315, w808315, w808315, ← G.w105532]
  congr 1
  funext i
  simp [zpow_add₀]

theorem w909533 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := v173046.v042732 fun _ => G.w808570 _ _

theorem w639807 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w456592 = G.w456592 := v173046.v042732 fun _ => G.w808570 _ _

variable {G} {n : M.tov747052.w775052ˣ}

theorem w816665 (h₀ : n • G.w₀ = G.w456592) (h₁ : n • G.w456592 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.w133563 (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.w413708 (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.w413708 (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem w600334 (h₀ : n • G.w₀ = G.w456592) (h₁ : n • G.w456592 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.w061948 fun b => ?_)
  simp only [Units.val_mul, w808315, mul_assoc, G.w984951, mul_smul_comm, w816665 h₀ h₁]
  rw [← mul_assoc, G.w984951, smul_mul_assoc]
  simp
end w067741

namespace w968921
variable (S : w968921 M)

def w916375 (α : K) : M.tov747052.w775052ˣ := S.w326896.v791575 α
def w340883 (β : K) : M.tov747052.w775052ˣ := S.w263446.v791575 β

theorem w934283 (α β : K) : S.w916375 (α + β) = S.w916375 α * S.w916375 β := S.w326896.w329248 α β
theorem w129168 (α β : K) : S.w340883 (α + β) = S.w340883 α * S.w340883 β := S.w263446.w329248 α β

theorem w512964 (α : K) (t : Kˣ) : S.w916375 (α * t) = (S.tow067741.tor id t)⁻¹ * S.w916375 α * S.tow067741.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.w326896.w470482 (fun i l => by simp [zpow_add₀]) α)

theorem w162664 (β : K) (t : Kˣ) : S.w340883 (β * (t : K)⁻¹) = (S.tow067741.tor id t)⁻¹ * S.w340883 β * S.tow067741.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.w263446.w470482 (fun i l => by simp [zpow_add₀]) β)

theorem w926324 (β : K) : S.tow067741.w055914 (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.w263446.v930599, S.idem]
  · rw [S.w317336 β a b hlt, S.w775305 a b hlt.ne]

theorem w085362 (α : K) : S.w916375 α • S.tow067741.w456592 = S.tow067741.w456592 :=
  v173046.v042732 fun _ => S.tow067741.w062545.2 fun a ha b hb => S.w764601 α a b (hb.trans_le ha)

theorem w959041 (β : K) : S.w340883 β • S.tow067741.w₀ = S.tow067741.w₀ := v173046.v042732 (S.w926324 β).w006465

theorem w163938 {s : K} (hs : s ≠ 0) : S.w916375 s • S.tow067741.w₀ = S.w340883 s⁻¹ • S.tow067741.w456592 := by
  have join : S.w916375 1 • S.tow067741.w₀ = S.w340883 1 • S.tow067741.w456592 := funext S.join
  have hu := S.w512964 1 (Units.mk0 s hs)
  have w573381 := S.w162664 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu w573381
  rw [hu, w573381, mul_smul, mul_smul, mul_smul, mul_smul, w067741.w909533, w067741.w639807, join]

theorem w056926 {s : K} (hs : s ≠ 0) : S.w340883 s • S.tow067741.w456592 = S.w916375 s⁻¹ • S.tow067741.w₀ := by
  rw [S.w163938 (inv_ne_zero hs), inv_inv]

theorem w052937 (α β : K) (w : v173046 M) : S.w916375 α • S.w916375 β • w = S.w916375 (α + β) • w := by rw [w934283, mul_smul]

theorem w599956 (α β : K) (w : v173046 M) : S.w340883 α • S.w340883 β • w = S.w340883 (α + β) • w := by rw [w129168, mul_smul]

theorem w749983 (w : v173046 M) : S.w916375 0 • w = w := by rw [w916375, S.w326896.w790008, one_smul]

theorem w316412 (w : v173046 M) : S.w340883 0 • w = w := by rw [w340883, S.w263446.w790008, one_smul]

theorem w321866 (t : K) (w : v173046 M) : w345583 S.w916375 S.w340883 t • w = S.w916375 t • S.w340883 (-t⁻¹) • S.w916375 t • w := by
  rw [w345583, mul_smul, mul_smul]

theorem w779050 {t : K} (ht : t ≠ 0) : w345583 S.w916375 S.w340883 t • S.tow067741.w₀ = S.tow067741.w456592 := by
  rw [w321866, S.w163938 ht, w599956, neg_add_cancel, w316412, w085362]

theorem w979381 {t : K} (ht : t ≠ 0) : w345583 S.w916375 S.w340883 t • S.tow067741.w456592 = S.tow067741.w₀ := by
  rw [w321866, w085362, S.w056926 (neg_ne_zero.2 (inv_ne_zero ht)), w052937, inv_neg, inv_inv,
    add_neg_cancel, w749983]

theorem w239474 {t : K} (ht : t ≠ 0) (a : K) :
    w345583 S.w916375 S.w340883 t • S.w916375 a • S.tow067741.w₀ = S.w340883 (-a / t ^ 2) • S.tow067741.w456592 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [w749983, S.w779050 ht, neg_zero, zero_div, w316412]
  rw [w321866, w052937]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, w749983, w959041, S.w163938 ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.w163938 h₀, w599956, e, S.w056926 (by           simp [*]), w052937, S.w056926 (by simp [*])]
    congr 2
    field_simp
    ring

theorem w826973 (t : Kˣ) :
    w345583 S.w916375 S.w340883 t * (w345583 S.w916375 S.w340883 1)⁻¹ = S.tow067741.tor (fun i => -2 * i - 1) t := by
  have conj : w345583 S.w916375 S.w340883 t = (S.tow067741.tor id t)⁻¹ * w345583 S.w916375 S.w340883 1 * S.tow067741.tor id t := by
    have hu := S.w512964 1 t
    have w573381 := S.w162664 (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at w573381
    rw [w345583, w345583, hu, w573381, inv_one]
    group
  rw [conj, mul_assoc _ (w345583 _ _ _), w067741.w600334 (S.w779050 one_ne_zero) (S.w979381 one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← w067741.w471381]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem w276131 {n : M.tov747052.w775052ˣ} (h₀ : n • S.tow067741.w₀ = S.tow067741.w456592) (h₁ : n • S.tow067741.w456592 = S.tow067741.w₀)
    (a : K) : S.tow067741.w055914 (n * S.w916375 a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [w067741.w816665 h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have w683382 : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.w326896.v930599, S.idem]
    · rw [S.w764601 a _ _ (by omega), S.w775305 _ _ (by omega)]
  calc S.π i * (n * S.w916375 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [w683382, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem w962127 {t : K} (ht : t ≠ 0) (a : K) :
    w345583 S.w916375 S.w340883 t * S.w916375 a = S.w340883 (-a / t ^ 2) * w345583 S.w916375 S.w340883 t := by
  set n := w345583 S.w916375 S.w340883 t
  have h₀ : n • S.tow067741.w₀ = S.tow067741.w456592 := S.w779050 ht
  have fix : ((S.w340883 (-a / t ^ 2))⁻¹ * (n * S.w916375 a * n⁻¹)) • S.tow067741.w456592 = S.tow067741.w456592 := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.w239474 ht, inv_smul_smul]
  have one : (S.w340883 (-a / t ^ 2))⁻¹ * (n * S.w916375 a * n⁻¹) = 1 := by
    refine Units.ext (w067741.w055914.v157865 ((S.w926324 _).mul (S.w276131 h₀ (S.w979381 ht) a)) fun i => ?_)
    simpa only [Stab, v173046.v001901, w067741.w456592, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem w507004 {t : K} (ht : t ≠ 0) (b : K) :
    w345583 S.w916375 S.w340883 t * S.w340883 b = S.w916375 (-(t ^ 2 * b)) * w345583 S.w916375 S.w340883 t := by
  have inv : w345583 S.w916375 S.w340883 (-t) = (w345583 S.w916375 S.w340883 t)⁻¹ := by
    simp only [w345583, w916375, w340883, inv_neg, w507429.w449052]
    group
  have h := S.w962127 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem v153612 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.tov747052.w775052ˣ, (∀ α, ρ (w059592 α) = S.w916375 α) ∧
    (∀ β, ρ (w427728 β) = S.w340883 β) ∧ ∀ t : Kˣ, ρ (w812066 t) = S.tow067741.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, w573381⟩ := w685308 S.w916375 S.w340883 S.w934283 S.w129168 (fun _ => S.w962127) (fun _ => S.w507004)
    fun s hs t ht => by
      have h := S.tow067741.w948305 (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.w826973, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, w573381, fun t => ?_⟩
  rw [← S.w826973, ← w080701.w826973]
  simp only [w345583, map_mul, map_inv, hu, w573381]
end w968921
end w357961.w080701
