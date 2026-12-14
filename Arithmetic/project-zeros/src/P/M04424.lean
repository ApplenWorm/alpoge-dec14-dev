module

public import P.M07945
import P.M11239
import P.M68929
import P.M26220
import P.M67128
import P.M20194
import P.M72055
import P.M12300
import P.M07097
import P.M67832
import P.M07785
import P.M98400
import P.M94734
import P.M89781
import P.M88122
import P.M00188
import P.M26432
import P.M77897
import P.M71103
import P.M99878
import P.M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.w950352

variable {w : w883580.w178017}

def w052881 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem w729310 (w : w883580.w178017) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).v133105 (v812354 (P : ℕ) C Z r) = w926984 (P : ℕ) (C.map (w357961.w080701.v343061 (P : ℕ)))
      (fun s => (w.core P).v133105 (Z (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))) (w357961.w080701.v343061 (P : ℕ) r) := by
  unfold v812354 Core.v133105
  rw [w761758]

private theorem w917358 (P : Nat.Primes) (x y : ℤ) : (x : w637941 P) = (y : w637941 P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (w637941 P) (P : ℕ)]

private theorem w800871 (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : w637941 P) : OnePoint (w637941 P))) ∧
      (∀ v, w377981 (w004295 (ν v)) (w904492.v749107 ((ν v : w637941 P) : OnePoint (w637941 P))) = 0) ∧
      w357961.w080701.v343061 (P : ℕ) (w052881 (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : w637941 P) : OnePoint (w637941 P))) ∧
      (w904492.v749107 (w357961.w080701.v343061 (P : ℕ) (w052881 (P : ℕ) pt))).1 * (pt.2 : w637941 P) =
        (w904492.v749107 (w357961.w080701.v343061 (P : ℕ) (w052881 (P : ℕ) pt))).2 * (pt.1 : w637941 P) ∧
      (∀ v, w357961.w080701.v343061 (P : ℕ) (v617641.v500975 (P : ℕ) (some (ν v))) = ((ν v : w637941 P) : OnePoint (w637941 P))) ∧
      Function.Injective fun v => v617641.v500975 (P : ℕ) (some (ν v)) := by
  have w775088 : ∀ a : ℤ, w357961.w080701.v343061 (P : ℕ) (v617641.v500975 (P : ℕ) (some a)) = ((a : w637941 P) : OnePoint (w637941 P)) :=
    fun a => by simp [w357961.w080701.v343061, v617641.v500975]
  have hinj : Function.Injective fun v => ((ν v : w637941 P) : OnePoint (w637941 P)) := by
    intro v v' h
    by_contra w713276
    exact hd v v' w713276 ((w917358 P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => w775088 (ν v), ?_⟩
  · simp [w377981, w004295, w904492.v749107]
  · rintro ⟨v, w573381⟩
    unfold w052881 at w573381
    split_ifs at w573381 with h0
    · simp [w357961.w080701.v343061] at w573381
    · have h2 : (pt.2 : w637941 P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective
        simpa using h
      simp [w357961.w080701.v343061] at w573381
      apply ho v
      rw [← w917358]
      push_cast
      rw [w573381]
      field_simp
  · unfold w052881
    split_ifs with h0
    · have h2 : (pt.2 : w637941 P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (w637941 P)) h0
        simpa using this
      simp [w357961.w080701.v343061, w904492.v749107, h2]
    · have h2 : (pt.2 : w637941 P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective
        simpa using h
      simp [w357961.w080701.v343061, w904492.v749107]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (w357961.w080701.v343061 (P : ℕ) (K := w637941 P)) h
    simp only [w775088] at this
    exact this

open Classical in
theorem w783863 {sc : w816080} (w890153 : w648824.w841544 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (w602379 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (w167635 : w318935 ν pt) (w240261 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (w449538 : (t : ℝ) ≤ sc.G) (R : ℕ) (w889387 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → w889322 w Γ) {o : ℝ} (ho : ∀ v, w790130 (z v) (R / t) o)
    (hz : ∀ v, v477383.v542217 (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : w131897 → Γ) (hX : w369767 X) :
    sc.ω.w953472 (1 / sc.T) fun P =>
      (Function.Injective fun v => v617641.v500975 (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (v617641.v500975 (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.w420401 P ((w482450 hν pt t R z).Y X))
          ((w.core P).v133105 (((k : ℝ≥0) * t)⁻¹ •
            v812354 (P : ℕ) (Finset.univ.image fun v => v617641.v500975 (P : ℕ) (some (ν v))) Z (w052881 (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w232560 : sc.T ≤ sc.G := sc.w935568
  have w217079 : (0 : ℝ) < t := lt_of_lt_of_le w735590 htT
  have w846707 : 0 < t := by exact_mod_cast w217079
  have w809222 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with w736681
  have w119855 : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w116903 : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have w764905 : ∀ v, ∃ w454046 : w.A.M.F, w.A.w152852 w454046 ∧ w904492.w327685 w454046 (2 * R + 2) ∧ w.d.D w454046 ≤ t * sc.G ^ 20 ∧
      dist w454046 (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, w020529, hud⟩ := ho v X hX
    exact w916172 w ((z v).mean X hX) w846707 w020529 hud (hz v X hX)
  choose w454046 w795877 w561134 w669210 w004111 using w764905
  have hℓ : ∀ v, dist (w904492.w381057 R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, w020529, hud⟩ := ho v X hX
    exact w975970 w846707 w020529 hud
  set w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => w004295 (ν v) with w101753
  have w557112 : ∀ v, (w858857 v).det = 1 := fun v => w734484 (ν v)
  have hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0 := w318072 hν
  set D₂ := w348812 w858857 w557112 hap w454046 (2 * R + 2) w561134 with w027689
  set F₂ := D₂.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 w167635.1
  have w190203 : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := w889114 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have w809102 : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (w482450 hν pt t R z).Y X = cc • ((w143472 hν t R z X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048 := rfl
  have w423081 := w904492.w477901 (w143472 hν t R z X) D₂ rfl _ w190203
  have w100591 : ∀ v, (w143472 hν t R z X).z v = w904492.w381057 R (t • (z v).Y X) := fun v => rfl
  have w775185 : ∀ v, D₂.z v = w454046 v := fun v => rfl
  simp only [w100591, w775185] at w423081
  have w833458 : ∀ v, dist (w904492.w381057 R (t • (z v).Y X)) (w454046 v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (w904492.w381057 R (t • (z v).Y X)) (t • (z v).Y X) (w454046 v)
    linarith [hℓ v, w004111 v, dist_comm (w454046 v) (t • (z v).Y X)]
  have w088329 : dist ((w482450 hν pt t R z).Y X) (cc • F₂.w219048) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, w357961.w903466.v039638]
    gcongr
    calc _ ≤ _ := w560912.w473092 (w280452 w.A) _ _
      _ ≤ _ := w423081
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => w833458 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with w691000
  have w220145 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [w691000]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have w781808 : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, v232916 (w858857 v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact w240261.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold v232916
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [w858857, w004295, w220145, hν']
  have hoff : ∀ v, w858857 v 0 0 * pt.1 + w858857 v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply w167635.2 v
    simp [w858857, w004295] at h
    linarith
  have hB : ∑ v, w.d.D (w454046 v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => w669210 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w009056 : (k : ℝ) ≤ sc.G := w602379.trans (hHT.trans w232560)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    have w043364 : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have w489823 : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have w531659 := w606095 w879478 w232560 hΛ (by positivity) hQ w489823 hL
  have hM1 := w780868 w.w727006 sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) w858857 w557112 hap w220145 hsup hp hoff w454046
    w561134 w795877 hB w531659
  have hM2 := w298822 sc.ω hν w167635 w119855 w602379 w240261.1 w240261.2.1 w240261.2.2
  have hn := w303545 w879478 w232560 hΛ (by linarith) hHT
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, w510453⟩, hfP⟩ := hPQ
  obtain ⟨w645393, w908846, w378519, w721173, w893072, w679872⟩ := w800871 P hd w510453
  refine ⟨w679872, fun y Z w512847 => ?_⟩
  set nd : Fin k → OnePoint (w637941 P) := fun v => ((ν v : w637941 P) : OnePoint (w637941 P)) with hnd
  set s : OnePoint (w637941 P) := w357961.w080701.v343061 (P : ℕ) (w052881 (P : ℕ) pt) with hs
  set w855427 : OnePoint (w637941 P) → (w.A.res P).M.F :=
    fun u => (w.core P).v133105 (Z (Function.invFun (w357961.w080701.v343061 (P : ℕ)) u)) with w489167
  have w476989 : ∀ v, w855427 (nd v) = t • (w.core P).v133105 (y v) := by
    intro v
    simp only [w489167, hnd]
    rw [← w893072 v, Function.leftInverse_invFun (w357961.w080701.v343061 (P : ℕ)).injective, w512847 v, Core.w460046]
  have hC : (Finset.univ.image fun v => v617641.v500975 (P : ℕ) (some (ν v))).map (w357961.w080701.v343061 (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).v133105 (cc • v812354 (P : ℕ) (Finset.univ.image fun v => v617641.v500975 (P : ℕ) (some (ν v))) Z
      (w052881 (P : ℕ) pt)) = cc • w926984 (P : ℕ) (Finset.univ.image nd) w855427 s := by
    rw [Core.w460046, w729310, hC]
  rw [htarget]
  have w141339 : v296260 ((w.A.res P).M.Sub Unit) = 1 := v155653.w136977 (w.A.res P)
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  set H₀ := w926984 (P : ℕ) (Finset.univ.image nd) w855427 s with w004413
  set w269440 : Fin k → ℝ := fun v => dist (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v)) with w672845
  have w228461 := hfP nd w645393 w908846 s w378519 w721173 w855427
  have w501867 : ∀ v, |((w.core P).v133105 (y v)).v463997| ≤ w269440 v := by
    intro v
    have h := w560912.w869930 w141339 (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v))
    rw [(w194888 P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have w342897 : |H₀.v463997| ≤ t * ∑ v, w269440 v := by
    rw [w004413, w931324 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := w855427) (s := s),
      Finset.sum_image (fun a _ b _ h => w645393 h)]
    simp only [w476989, w560912.w064075]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg w217079.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => w501867 v)
  have w829029 : dist (w.A.w420401 P F₂).w219048 H₀ ≤ dist (w.A.w420401 P F₂) H₀ + |H₀.v463997| := by
    set G₀ := w.A.w420401 P F₂
    have h1 := w560912.w633724 w141339 G₀.w219048 H₀
    rw [w560912.w549154 w141339, w560912.w432460 w141339] at h1
    have h2 := w560912.w473092 w141339 G₀ H₀
    have h3 := dist_nonneg (x := G₀.w219048) (y := H₀.w219048)
    have h4 := dist_nonneg (x := G₀.w219048) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have w911673 := abs_nonneg H₀.v463997
    have h7 := sq_abs H₀.v463997
    have hb2 : dist G₀.w219048 H₀.w219048 ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have w158765 : dist G₀.w219048 H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.v463997|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, w911673]
    nlinarith only [w158765, h4, h5, w911673]
  have w911405 : ∀ v, dist (w.A.w420401 P (w454046 v)) (w855427 (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * w269440 v := by
    intro v
    rw [w476989 v]
    have h1 : dist (w.A.w420401 P (w454046 v)) (w.A.w420401 P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (w586893 P _ _).trans (w004111 v)
    have h2 : dist (w.A.w420401 P (t • (z v).Y X)) (t • (w.core P).v133105 (y v)) = t * w269440 v := by
      rw [v746865.w817772, w357961.w903466.v039638]
    linarith [dist_triangle (w.A.w420401 P (w454046 v)) (w.A.w420401 P (t • (z v).Y X)) (t • (w.core P).v133105 (y v))]
  have hsum : ∑ v, dist (w.A.w420401 P (w454046 v)) (w855427 (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, w269440 v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * w269440 v) := Finset.sum_le_sum fun v _ => w911405 v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have w961152 : dist (w.A.w420401 P (cc • F₂.w219048)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, w269440 v) +
        t * ∑ v, w269440 v) := by
    rw [v746865.w817772, Lift.w767305, w357961.w903466.v039638]
    gcongr
    linarith
  have w658202 : dist (w.A.w420401 P ((w482450 hν pt t R z).Y X)) (w.A.w420401 P (cc • F₂.w219048)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (w586893 P _ _).trans w088329
  have w631905 := dist_triangle (w.A.w420401 P ((w482450 hν pt t R z).Y X)) (w.A.w420401 P (cc • F₂.w219048)) (cc • H₀)
  set w224615 := ∑ v, w269440 v with hSd
  have w666504 : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [w809102]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * w224615) + t * w224615) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * w224615 / k := by
    rw [w809102]; field_simp; ring
  have w694113 : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le w217079
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [w879478, w809222]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have w033666 : 2 * w224615 / k = 2 * (∑ v, dist (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v))) / k := rfl
  have w571671 : 0 ≤ 1 / (t : ℝ) := by positivity
  have w941877 : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have w207706 : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have w816711 : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have w337210 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [w631905, w658202, w961152, e1, e2, w694113, w033666, w571671, w941877, f1, f2, w207706, w816711, w337210]

end w920300.v173046.w658928
