import P.M89658
import P.M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E.w816080 (w660530)
open w439130.G (w036615 w536022)

private theorem w192023 {A : v166225} {c : ℝ} (hL : v602443 A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.v132842 q).w907786 p = 0) {T T' : A.M.Sub Unit} (w795580 : A.v957260 T' = A.v957260 T) :
    A.w389865 q p T - Real.log (q : ℕ) * (√(w919496.v560712 T T') * dist p v887503.o) ≤ A.w389865 q p T' := by
  have h := (hL.twist.w994276 q p p hp hp).2.2 T T'
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 w463900
  rw [mul_sub] at hb
  simp only [v166225.w389865, w795580]
  linarith

private theorem w606554 {A : v166225} {n : ℕ} {K : v479324 A n} (hN : K.w306008) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.w485201 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.w654653 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have w376869 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have w820765 := (hN.w654653 8).ne'
  have w382981 := (hN.w654653 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg w463900 hr0) (by have := hN.w654653 15; positivity)
    _ = K.w485201 7 * K.J := by
        rw [v479324.w485201, v479324.lam, w376869]
        field_simp

private theorem w081529 (w731930 : w977764) {A : v166225} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ) (hN : K.w306008)
    (hS : v088177 K dep τ) {T T' : A.M.Sub Unit} {U : w077784 K dep}
    (h : a.w059462 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.w059462 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    w919496.v560712 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.w695891 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (w731930 a hN hS).2 T T' U _ _ 3 3 h h' hc
  have w264636 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.w654653 32) (hN.v321964 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.v170258 zero_le_one (by norm_num)
  have w687945 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.w654653 30) (hN.v321964 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.w654653 32)).le
  linarith

private theorem w508105 {A : v166225} {n : ℕ} {K : v479324 A n} (hN : K.w306008) :
    K.w485201 4 * K.J + K.w485201 7 * K.J + K.w485201 10 * K.J ≤ K.w485201 2 * K.J := by
  have h1 := hN.w841343 (i := 4) (j := 7) (by norm_num)
  have h2 := hN.w841343 (i := 7) (j := 10) (by norm_num)
  have h3 := hN.w059576 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.w317451 4
  have h := mul_le_mul_of_nonneg_right (show K.w485201 4 + K.w485201 7 + K.w485201 10 ≤ K.w485201 2 by linarith)
    hN.w705503.le
  rw [add_mul, add_mul] at h
  exact h

theorem w539748 : w211748 := by
  intro _ w731930 w514042 A n ι _ _ K dep τ a hN hS V z x hz hx w869464
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.w727006
  set l := V.w499190 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have w985800 : -(K.w485201 4 * K.J) ≤ A.w389865 a.q a.Λ T₀ := V.w983705 _ _ _ hb
  have hadm : ∀ w, a.w668408 w → w878527 K a.q a.w892880 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have w824459 : a.w668408 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := w514042 a hN hS V
  have w313712 : ∀ T, A.w362792 (a.mv 0) T = T := fun T => by
    rw [a.w396783]
    exact A.v089970.one Unit T
  have w601594 : A.v968609 T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.w616100 0 (hadm 0 w824459))).1.1
    rwa [w313712] at this
  have hinv : ∀ g : w354531, A.w389865 a.q (g • a.Λ) (A.w362792 g T₀) = A.w389865 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ w601594
  have w795580 : ∀ g : w354531, A.v957260 (A.w362792 g T₀) = A.v957260 T₀ := fun g => A.w241300 g w601594
  have hvol : ∀ g : w354531, (A.v132842 a.q).w907786 (g • a.Λ) = 0 :=
    fun g => (A.w713460 a.q g a.Λ).1.trans a.w907786
  have hsum := w508105 hN
  have w513829 := hN.w705503
  have w726358 := hN.w317451 7
  have w500233 := hN.w317451 10
  have w483043 := mul_pos w500233 w513829
  change -(K.w485201 2 * K.J) ≤ A.w389865 a.q (a.mv z • a.Λ) (A.w362792 (a.mv x.y) T₀)
  rcases w869464 with hy | ⟨hy, hst⟩ | ⟨w333658, w387345⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, w313712]
    have w857782 := (hv1 (a.mv z) z x.s x.t l hW (a.w616100 z (hadm z hz))).2 hst
    have w404670 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.w616100 0 (hadm 0 w824459))).2 hst
    rw [w313712] at w404670
    have hd : w919496.v560712 (A.w362792 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      w081529 w731930 a hN hS w857782 w404670
    have hc := w192023 hL (hvol (a.mv z)) (T := A.w362792 (a.mv z) T₀) (T' := T₀)
      (w795580 (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) v887503.o = dist a.Λ v887503.o := by
      calc dist (a.mv z • a.Λ) v887503.o = dist (a.mv z • a.Λ) (a.mv z • (v887503.o : A.X a.q)) := by
            rw [(A.w713460 a.q (a.mv z) v887503.o).2]
        _ = dist a.Λ v887503.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) v887503.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.w994276
    have hm : Real.log (a.q : ℕ) * (√(w919496.v560712 (A.w362792 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) v887503.o) ≤ K.w485201 7 * K.J := w606554 hN hd dist_nonneg hlip
    clear hv1 w857782 w404670 hlip hdist hinv w795580 hvol w313712 w601594
    linarith
  · rw [w333658, a.w396783, one_smul]
    obtain ⟨h, w061861, hoff⟩ := a.small x.y w387345
    have w112154 := (hv1 h x.y x.s x.t l hW hoff).1
    have w137398 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.w616100 x.y (hadm _ hxa))).1
    have hd : w919496.v560712 (A.w362792 h T₀) (A.w362792 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      w081529 w731930 a hN hS w112154 w137398
    have hc := w192023 hL a.w907786 (T := A.w362792 h T₀) (T' := A.w362792 (a.mv x.y) T₀)
      ((w795580 (a.mv x.y)).trans (w795580 h).symm)
    have hm := w606554 hN hd dist_nonneg a.w994276
    have w399197 := (hL.twist.w994276 a.q a.Λ (h • a.Λ) a.w907786 (hvol h)).1 (A.w362792 h T₀)
    rw [hinv, dist_comm] at w399197
    have w495259 := (abs_le.1 w399197).1
    clear hv1 w112154 w137398 hoff hinv w795580 hvol w313712 w601594 w399197
    linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w110496

theorem w388116 {A : v166225} {n : ℕ} (K : v479324 A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.v129527) * K.val f := by
  simp only [v479324.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem w419725 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have w970897 : (0 : ℝ) < (Q' : ℝ) := (hK.w654653 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.w705503 (hK.w654653 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' w970897).2 h).trans (div_le_div_of_nonneg_left hK.w705503.le (hK.w654653 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.v170258 hK.w705503.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end w110496

theorem w456246 : w042132 := by
  classical
  intro A T K a Q' M w197654 y e hK hQ w337813 hι hV
  have hN := hK.num
  have w190203 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have w463900 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.w986325 (Fin w197654.length × T.ι) (fun p => y (w197654.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul w337813 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ w197654 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ w197654, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + w168457 (y v l)) := by
    intro v w573381 l
    have hs := (List.mem_iff_get.1 w573381).choose_spec
    have := hc' ((List.mem_iff_get.1 w573381).choose, l)
    simp only [hs] at this
    simp only [d, w573381, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := w110496.w419725 hN hQ w190203 (e v l) (hV.adm v l).2
    by_cases w573381 : v ∈ w197654
    · exact ((hd v w573381 l).2.2 I).trans hx
    · simp only [d, w573381, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.w892880 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.w382937 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.w705503.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.w892880 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 w463900
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.w892880 l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v w573381 => ?_, fun v w573381 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.w892880 l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg w190203.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.w892880 l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg w190203.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases w573381 : v ∈ w197654
      · exact (hd v w573381 l).2.1 hy
      · funext I
        simp only [d, w573381, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v w573381
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v w573381 l).1
    rw [w110496.w388116, ← h1]
    push_cast
    ring

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.G (w036615 w536022)

namespace w167966

variable {ι : Type} {dep : ι → ℕ}

def w330283 {R : Type} [One R] (u : ι → R) : w536022 dep → R
  | (_, false) => 1
  | (β, true) => u (G.w036615.v153197 β)

theorem w855057 {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : w536022 dep) :
    IsUnit (w330283 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem w743485 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (v608917 p))
    (c : σ → v608917 p) (hc : ∀ α, IsUnit (c α)) (hw : w012146 w) :
    w012146 (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (w080701.w702044 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold w012146
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end w167966

open w167966 in
theorem w790557 : w805781 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => w330283 u α * P.2 (K.w581994 (w536022 dep) α l),
    w743485 _ _ (w855057 hu) (((hR K).1 (w536022 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.v099498 dep y fun α l => w330283 u α * P.2 (K.w581994 (w536022 dep) α l)) =
      Matrix.of fun α l => w330283 u α * P.2 (w346892 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.v099498, w346892, w330283, ← hy]
      ring
    · rfl
  simp only [w130487, w411932, v501792.v749107, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).w515110.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (w855057 hu))

end w439130.w906888.w682013.v992012

end

end

noncomputable section
namespace w439130.w906888.w682013.v992012

private theorem w308589 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have w146387 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have w715732 : 0 < Q ^ 100 := by positivity
  have w320070 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ w715732
  have w556976 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have w951890 : Q ≤ Q ^ 100 := le_self_pow w146387 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right w146387 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have w294697 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem w438107 {J u v x z : ℝ} (hu : 0 < u) (w573381 : v ≤ u ^ 4) (w513829 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have w265392 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ w265392).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ w265392, mul_comm J]
    exact mul_le_mul_of_nonneg_right w573381 w513829
  exact ⟨hx, by linarith, h1⟩

private theorem w850671 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (w431371 : 8 * x * u ^ 4 ≤ z) (w925840 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have w333658 : 0 ≤ z := le_trans (by positivity) w431371
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg w333658 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem w417016 : w441343 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, w293824, hV, hUt⟩ := hP.w118401
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨w513829, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, w127002, w204459⟩ := w308589 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, w302672⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have w406998 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have w134693 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have w247376 : (n : ℝ) ≤ U := by exact_mod_cast w293824.trans w127002
  have w640354 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast w204459
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have w038255 : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have w857782 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ w038255
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := w406998.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.w969710.v533259 n * 530 := by
    unfold E.w969710.v533259
    omega
  have w984489 : t ^ 4 ≤ J := (pow_le_pow_right₀ w038255 hK).trans hKW
  have w072795 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have w654578 : t ≤ t ^ 2 := le_self_pow₀ w038255 (by norm_num)
  have w918564 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (w072795.trans w654578) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := w984489
  have w632629 : 0 ≤ J := le_trans (by positivity) w918564
  have w295866 : J ≤ V * J := le_mul_of_one_le_left w632629 (by linarith)
  have w074339 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have w246865 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have w745159 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [w505684, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact w438107 hu0 hV4 w632629 le_rfl (by linarith)
    · exact w438107 hu0 hV4 w632629 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ w857782 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := w850671 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact w438107 hu0 hV4 w632629 h1 h2
  · have hcard : (w505684 p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold w505684
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => w140411.w926195 (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ w857782 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul w204459 hp₂
      omega
    have w439582 : ((w505684 p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have w728137 : 100 * (n : ℝ) * (w505684 p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) w439582 (Nat.cast_nonneg _) (by positivity)
    have w911673 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have w264636 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have w000344 : t ≤ t ^ 3 := le_self_pow₀ w038255 (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end w439130.w906888.w682013.v992012

end
