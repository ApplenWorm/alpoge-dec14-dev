module

public import P.M78171

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

theorem w381072 {a b Z S β m : ℝ} (hS : 0 ≤ S) (w329909 : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 w329909)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left w329909 hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def v272779 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem w224038 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (v272779 k v : K) := fun v w h => by
  simp only [v272779, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem w248672 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    w837720 K !![1, ((v : ℕ) : ℤ); 0, 1] = w904492.w004295 (((v272779 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w904492.w004295, w837720, v272779]

def w480057 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (hk : Function.Injective fun v => (v272779 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, w904492.w327685 (z v) R) : w904492.v999155 M k where
  g v := w837720 K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [w837720, Matrix.det_fin_two]
  w560302 v w h e := h (hk (by simpa [w837720, v272779, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem w114461 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k)
    (hg : ∀ v, D.g v = w837720 K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.w932892 ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [w904492.v999155.v957874, hg, w837720] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j k : ℕ} {lam η α : ℝ} (S : w379801 w103826 n lam η)

theorem w348189 (hk : k ≤ p) (D : w904492.v999155 w103826.M k) (hg : ∀ v, D.g v = w837720 _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.w932892 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.v892529 (Q, (1 : ℤ))) (S.v133105 (w512847 p (v272779 k) x Q)) ≤ ∑ v, dist (D.z v) (S.v133105 (x v)) := by
  have hc := w224038 (AlgebraicClosure (ZMod p)) p hk
  have e : D.v892529 (Q, (1 : ℤ)) = w512847 p (v272779 k) D.z Q := by
    rw [w994040 p hc w103826.mass D (fun v => (hg v).trans (w248672 _ v)), ← D.w775319 hQ, Int.cast_one]
  rw [e, w379801.v133105, ← w342852 p hc]
  exact w511303 p hc _ _ Q

def w501155 {W : w630197 p} (T : v298554 W n lam η) (j : ℕ) (α : ℝ) (E E' : w131897 → ZMod (p ^ n)) : W.M.F :=
  w170394 η lam • (T.w950745 j α E ⊞₂ T.G j E')

theorem w012465 {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : w131897 → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : w103826.M.F} {δ : ℝ} (h : ∀ E E', w648824 s E X → w648824 s E' Y → dist z (S.v133105 (w501155 S.T j α E E')) ≤ δ) (g : w328301)
    {E E' : w131897 → ZMod (p ^ n)} (hE : w648824 s E (w205776 g X)) (w745764 : w648824 s E' (w205776 g Y)) :
    dist (g • z) (S.v133105 (w501155 S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (w081802 hE hX) (w081802 w745764 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.w787094, w501155, w501155, smul_comm, w497732, (w678998 S.T hj hα).eqv _ _ hE.1,
    (S.T.w907751 j hj.le).eqv _ _ w745764.1]

theorem w215590 {W : w630197 p} (T : v298554 W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ v489123 η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : w369767 E) (w745764 : w369767 E') :
    w225675 (w501155 T j α E E') ≤ 2 * lo η lam * √(n * v489123 η) := by
  rw [w501155, w889675, w170394, Real.coe_toNNReal _ hl]
  have := (w342624 _ _).trans (add_le_add (w070728 T hj hα hw hE) (w256776 T hj.le hw w745764))
  nlinarith

theorem w568453 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (w901225 : 0 ≤ Z) (w512847 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have w551961 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : w875043 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem w376545 {W : w630197 p} (T : v298554 W n lam η) :
    let x := fun v : Fin k => w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂
    (∀ v, (k * w225675 (x v)) ^ 2 - w225675 (w512847 p (v272779 k) x Q) ^ 2 ≤ 2 * k * lo η lam * (v579514 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * w170394 η lam)⁻¹ • w512847 p (v272779 k) x Q)
      (T.w950745 j (α - 1 / k) (v642264 E₁ E₂ Q) ⊞₂ T.w950745 j (1 / k) E₂) ≤ η * √(2 * v489123 η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.w903478 j hj k (v272779 k) Q α E₁ E₂ (by omega) (w224038 _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.w419725, hw.small]

include hl
theorem w781696 {h : w103826.M.F} {e : ℝ}
    (hh : dist h (S.v133105 (w512847 p (v272779 k) (fun v => w501155 S.T j α (v642264 E₁ E₂ (v272779 k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * w170394 η lam)⁻¹ • h) (S.v133105 (S.T.w950745 j (α - 1 / k) (v642264 E₁ E₂ Q) ⊞₂ S.T.w950745 j (1 / k) E₂)) ≤
      e + 2 * η * √(v489123 η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.w406919]
  have h₁ := (w376545 hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.w739804, S.w460046] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [w903466.v039638, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, w170394, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * v489123 η) ≤ 2 * √(v489123 η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * v489123 η) / k ≤ η * (2 * √(v489123 η)) / k := by gcongr
      _ = _ := by ring

theorem w682598 {W : w630197 p} (T : v298554 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(v489123 η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - w225675 (w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂)| ≤ β)
    (hb : |b - w225675 (w512847 p (v272779 k) (fun v => w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * v489123 η) := by
  set x := fun v : Fin k => w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.w406919]
  have hw0 : 0 ≤ v489123 η := by linarith [hw.w622578, hw.pos]
  have w901225 : 0 ≤ ∑ v, w225675 (x v) := Finset.sum_nonneg fun v _ => w603083 _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => w225675 (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have w512847 : ∑ v, w225675 (x v) ≤ k * w225675 (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (w376545 hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, w225675 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (w381072 (m := k * lo η lam * ((1 + η) * lo η lam * √(v489123 η) ^ 2)) (w603083 _)
    (w100240 p (w224038 _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ w901225 w512847 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := w568453 (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (v489123 η)) hη ((abs_nonneg _).trans hb) hβ w901225 (w512847.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact w215590 T hj ⟨by linarith, hα'⟩ hw0 hlo (w926828 hE _) (w250976.1 hE).2.1

end w357961.w080701.v645675
