module

public import P.M07097
public import P.M90956
public import P.M38654

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open w904492 v747052.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

theorem w918014 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ w741098 g e i j := by
  rw [w741098, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [w881701, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem w710200 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : w741098 g e i j = 0 := by
  have := w918014 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem w073339 (a c : A) (j i : Fin e) :
    w741098 !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : w881701 !![1, a; 0, c] 0 = X + C a := by simp [w881701]
  have l' : w881701 !![1, a; 0, c] 1 = C c := by simp [w881701]
  rw [w741098, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def v393700 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * w741098 !![1, a; 0, c] e

theorem w128348 {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem v923797 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    v393700 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [v393700, w128348 h, w073339]
  rfl

theorem w815202 {q : ℕ} (h : q ≤ e) (a c : ℕ) : w837720 ℚ (v393700 (a : ℤ) c q e) = v393700 (a : ℚ) c q e := by
  ext j i
  simp [v923797 h]

theorem w154964 {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (v393700 a c q e * w741098 g e) j i := by
  rw [v393700, Matrix.mul_assoc, ← w582074, w128348 h]
  simpa [Matrix.mul_apply] using w918014 (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w866007 {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (w264436 U).map t ≤ w264436 V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun k => ?_
  have : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [w830422]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((w380618 _ _).1 hx i))

def v010477 (z : M.F) (R e : ℕ) : M.Sub (Fin e) := w264436 fun j : Fin e => z.step (R - j)
def v272779 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (v010477 z R e).map (w741098 g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem w797830 : v272779 1 z R e = v010477 z R e := by rw [v272779, w593872, v747052.Sub.v117787]

theorem w996897 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : v272779 g' z R e ≤ v272779 g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [v272779, e₁, w582074, ← v747052.Sub.v708928]
  refine v146988 _ (w866007 fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (w710200 e₂ hlt)

theorem w484669 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    v272779 g' z R e = v272779 g z R e :=
  le_antisymm (w996897 hg h) (w996897 hg' (by linear_combination -h))

theorem w719583 (hγ : γ.det ≠ 0) : (v272779 (g * γ) z R e).v663963 (w741098 γ e) = v272779 g z R e := by
  rw [v272779, w582074, ← v747052.Sub.v708928, v466605,
    v751309 (Matrix.nonsing_inv_mul _ (w879700 hγ e).isUnit), sup_bot_eq, v272779]

theorem w107687 (hz : w327685 z R) (he : 2 * R ≤ e) : v010477 z R e = (w022620 z R).v663963 (trunc K (2 * R) e) := by
  have w581434 : ∀ x : Fin e → M.W, v089970 M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    w216599 _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine w998530 fun x => ?_
  rw [v205885, w581434, v010477, w022620, w380618, w380618]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact v900321 _

theorem w278522 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : w327685 z R)
    (he : 2 * R ≤ e) : v272779 g z R e = (w022620 z R).v663963 (v393700 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← w719583 hγ, v393700, ← v915491, ← w107687 hz he, ← w797830,
    w484669 (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : v999155 M k}

theorem w344192 (D : v999155 M k) (e : ℕ) : D.w915440 e = ⨅ v, v272779 (D.g v) (D.z v) (D.R v) e := rfl

theorem w971134 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.w915440 e = D.w915440 e := by
  rw [w344192, w344192, hz, hR]
  exact iInf_congr fun v => w484669 (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem w132574 (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.w932892 p) :
    D'.w932892 p ∧ D'.v892529 p = D.v892529 p := by
  have hp' : D'.w932892 p := ⟨hp.1, fun v => by rw [v999155.v957874, hg]; exact hp.2 v⟩
  refine ⟨hp', w560912.ext (funext fun a => ?_)⟩
  have idx : D'.v498322 a = D.v498322 a := by rw [v999155.v498322, v999155.w492462, hR]; rfl
  rw [D'.w542641 hp', D.w542641 hp, w971134 hg hz hR, idx]

theorem w132795 (D : v999155 M (k + 1)) (D₀ : v999155 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.w915440 e = D₀.w915440 e ⊓ v272779 (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have w118672 : ∀ v, v272779 (D₀.g v) (D₀.z v) (D₀.R v) e = v272779 (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact w484669 (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [w344192, w344192]
  simp only [w118672]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem w304395 (D : v999155 M k) (he : 2 * D.w492462 ≤ e) :
    w322504.w553964 (D.w915440 e) = (e - 2 * D.w492462) * M.v296260 + ∑ v, ((D.z v).v463997 + D.R v * M.v296260) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.w872725]
  push_cast
  ring

theorem w240672 (hz : w327685 z R) : w322504.w553964 (w022620 z R) = z.v463997 + R * M.v296260 := by
  rw [w022620, w918782, hz.w499633, ← Fin.sum_univ_eq_sum_range fun i => w322504.w553964 (z.step (R - i))]

end w339620
end w357961
