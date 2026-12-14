module

public import P.M07945
public import P.M26220
public import P.M67128
public import P.M20194
public import P.M72055
public import P.M12300
public import P.M07097
public import P.M67832
public import P.M07785
public import P.M98400
public import P.M94734
public import P.M89781
public import P.M88122
public import P.M00188
public import P.M26432
public import P.M77897
public import P.M71103
public import P.M99878
public import P.M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w950352

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

set_option maxHeartbeats 800000 in
open Classical in
theorem w780868 {A : v746865} {d : v622112 A} (hA : d.w339979 2000) (ω : v052466) {δ ε : ℝ}
    (w522544 : 0 < δ) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {Hn : ℕ} (w691000 : 1 ≤ Hn)
    (hH : ∀ v, v232916 (w858857 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, w904492.w327685 (y v) R) (hfin : ∀ v, A.w152852 (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (w531659 : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.w953472 ε fun P => ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
      (w904492.v749107 s).1 * (p.2 : w637941 P) = (w904492.v749107 s).2 * (p.1 : w637941 P) → ∀ z : OnePoint (w637941 P) → (A.res P).M.F,
        dist (A.w420401 P ((w348812 w858857 w557112 hap y R hint).v565840.v892529 ((p.1 : ℚ), (p.2 : ℚ))))
          (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.w420401 P (y v)) (z (nd v)) := by
  classical
  have w859421 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := w952030 w858857 w557112 hap y R hint hfin Hn hH with hE
  have hEF : (w348812 w858857 w557112 hap y R hint).v565840.v892529 ((p.1 : ℚ), (p.2 : ℚ)) = E.v892529 (v385319 p) :=
    w419384 _ (w889114 0 zero_ne_one hp) (w192740 w557112 hap hp hoff y R hint) (by simp only [v385319]; ring)
  have w181890 : (E.w492462 : ℝ) = k * R := w101984 w858857 w557112 hap y R hint
  have w081051 : ∀ v, E.z v = y v := fun _ => rfl
  have w607824 : E.w858857 = w858857 := rfl
  have w271495 : E.H = Hn := rfl
  obtain ⟨w336717, w182489, w385363, w602152⟩ := hA.goodReduction E
  have w835017 : (0 : ℝ) ≤ k * R := by positivity
  have w823810 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le w835017 with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast w691000
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.w492462 * w336717 P / δ ^ 2
  have w029106 : ∀ P, 0 ≤ f P := fun P => by have := w182489 P; positivity
  have w654999 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := w385363 ω.S
    have hXE : 2 * (E.w492462 : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)) ≤ X := by
      rw [w181890, hX]
      simp only [w081051, w271495]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.w492462 / δ ^ 2 * ∑ P ∈ ω.S, w336717 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.w492462 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [w181890]; ring
  refine v052466.w953472.mono ω (v052466.w965994 ω f w029106 (K := 1) one_pos w654999) w531659 ?_
  intro P _ hfP nd hinj hnd s hs w721173 z
  have w228461 : 4 * (E.w492462 : ℝ) * w336717 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.w492462 : ℝ) * w336717 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have w908846 : ∀ v, ((w858857 v 0 0 : ℤ) : w637941 P) ≠ 0 ∨ ((w858857 v 0 1 : ℤ) : w637941 P) ≠ 0 := by
    intro v
    by_contra hc
    push Not at hc
    have h1 := congrArg (fun x : ℤ => (x : w637941 P)) ((Matrix.det_fin_two (w858857 v)).symm.trans (w557112 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := w788650 (w859421 (w637941 P)) w721173
  have w613515 : ∀ v, w377981 (w858857 v) ((p.1 : w637941 P), (p.2 : w637941 P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, w917966 (w908846 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [w377981, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have w078872 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 : ℤ) : w637941 P) = 0 :=
      (CharP.intCast_eq_zero_iff (w637941 P) P _).2 hdvd
    push_cast at hm
    apply w917966 (w908846 v) (hnd v)
    have hw := hnd w
    simp only [w377981] at hw
    rcases w908846 w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((w858857 v 0 0 : ℤ) : w637941 P) * hw - (w904492.v749107 (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (w904492.v749107 (nd w)).1 * hm + ((w858857 v 0 1 : ℤ) : w637941 P) * hw
  obtain ⟨E', w745764⟩ := E.w492455 P (by rw [w607824]; exact w078872)
  have w535388 : E'.w932892 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases w859421 (w637941 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := w613515 v
      simpa [w904492.v999155.v957874, w745764.1 v, w607824, w837720, w377981] using this
  have w088329 : dist (A.w420401 P (E.v892529 (v385319 p))) (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) < δ / 2 := by
    have h := (w602152 P E' w745764).2 p w535388
    have h0 := dist_nonneg (x := A.w420401 P (E.v892529 (v385319 p))) (y := E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)))
    nlinarith only [h, h0, w228461, w522544]
  let z' : OnePoint (w637941 P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.w420401 P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.w420401 P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have w837062 : w926984 (P : ℕ) (Finset.univ.image nd) z' s = E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    rw [w986345 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, w017031 E' _ hc0, w515373 E' w535388]
    · have := hnd v
      simpa [w904492.v999155.v957874, w745764.1 v, w607824, w837720, w377981] using this
    · rw [w745764.2.1 v, hz' v, w081051 v]
  rw [hEF]
  calc dist (A.w420401 P (E.v892529 (v385319 p))) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.w420401 P (E.v892529 (v385319 p))) (w926984 (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (w926984 (P : ℕ) (Finset.univ.image nd) z' s) (w926984 (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [w837062]; exact w088329.le
        · exact w228926 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.w420401 P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem w298822 (ω : v052466) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (w167635 : w318935 ν pt) {H : ℝ} (w119855 : 1 ≤ H) (w121855 : (k : ℝ) ≤ H) (w198784 : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.w953472 (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := w167635.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have w832989 : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have w428881 : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have w595136 : N₁ * N₂ ≠ 0 := mul_ne_zero w832989 w428881
  have w701380 : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have w502370 : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => w701380 _ (h1 v)
  have w203211 : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => w701380 _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact w198784 v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (w198784 v) (w198784 v')
      _ = 2 * H := by ring
  have w587115 : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast w832989)) (abs_ne_zero.2 (by exact_mod_cast w428881))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ w505379 : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ w505379 : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul w121855 w121855 w532320 (by linarith)
      nlinarith
    linarith
  have hM := w368653.w197660 ω w595136
  have w437587 : 0 < ω.Λ := ω.w077387
  refine v052466.w953472.mono ω hM (div_le_div_of_nonneg_right w587115 w437587.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem w606095 {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (w307765 : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans w743664
  have w736210 : 0 < G := by linarith
  have w404670 : 0 < T := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w268925 : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos w736210 n
  have w437587 : 0 < Λ := lt_of_lt_of_le (w268925 100) hΛ
  have w376242 : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ w307765 hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have w815241 : 0 ≤ Q ^ 2 := sq_nonneg Q
  have w911673 : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have w660186 : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with w262360 | w262360
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) w815241) w262360
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := w268925 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ w437587 (by positivity)]
  have w944431 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
  have w857782 : 2 * T ≤ 2 * G := by linarith
  have w081660 : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have w715732 : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := w268925 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem w303545 {G T Λ H : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (w152520 : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans w743664
  have w736210 : 0 < G := by linarith
  have w404670 : 0 < T := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (pow_pos w736210 100) hΛ
  rw [div_le_div_iff₀ w437587 (by positivity)]
  have w050718 : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w152520 (hH.trans w743664) 3
  have w796075 : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have w715732 : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos w736210 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end w920300.w950352
