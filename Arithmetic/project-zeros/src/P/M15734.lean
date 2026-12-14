module

public import P.M98452
public import P.M14906
public import P.M39578
public import P.M21588
public import P.M90504
public import P.M11583
public import P.M98193
public import P.M66618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w224956
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373 w883580.Field.v690086 w357961.w903466 w357961.w080701.w063112
  w357961.w080701.v724198

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w745615 {m Q : ℕ} [NeZero Q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨w251034, hIn, -⟩ := w774467.v075138 ha
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, ⟨-, -, w874779, hlo, -⟩⟩, -, -, w916902⟩, -, -⟩ := ha
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.w487912
  have hτ := sc.w282656
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w651980 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ w813904 (by omega)).trans hlo
  have w971163 : 0 < sc.lo := by linarith
  have w597482 : 0 ≤ sc.Y := hP0.trans w768970
  have w022361 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 w768970 m
  have w158248 : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have w206306 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg w597482 m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, w158248⟩
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w113289 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.w809109 25 with h | h
    · linarith
    · have h2 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have w190203 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w102908 : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ w190203]
  have w004160 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right w665466 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have w036682 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have w857546 : 0 ≤ sc.Y ^ m := pow_nonneg w597482 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left w022361 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left w102908 (by linarith)

theorem w727510 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    |w530770 (R.w293067 a q X) (w851296 w.W X) - w850857 m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨w251034, hIn, hn⟩ := w774467.v075138 ha
  obtain ⟨w532384, hsupp, -⟩ := w862178.w518490 w009678 ha
  have w113289 := w862178.w452829 ha
  have w430552 := w862178.w353427 R hc w009678 ha hq hX
  obtain ⟨-, w465248, w595136⟩ := w774467.w777609 R ha hq hX
  set x := R.w293067 a q X with w099048
  have w112085 : w.v090508 x sc.G sc.G sc.e := w465248
  have hN : sc.ω.w953472 (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
      w.w356504 P (w816080.depth sc m).n sc.τ E (fun _ => w.w623945 1 X) →
        dist (w.v040221 P x) (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E) ≤ sc.e := w595136
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact w532384 i.2
  have w839132 : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), w883580.Cone.v296260 (P : ℕ) (w816080.depth sc m).n (a i.2) = w850857 m a := by
    intro P hP _
    rw [w862178.w281321 (fun τ => w883580.Cone.v296260 (P : ℕ) (w816080.depth sc m).n (a τ))]
    unfold w850857
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact w551062 w.w012600 P (w532384 τ).1 (hsupp τ) (sc.w694196 P hP).1
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w251178 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  have w689903 : sc.e ≤ 1 := by linarith
  have hτ := sc.w282656
  have w239805 := sc.w840497
  have w267994 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ w404670]; linarith
  have w807921 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) w267994 4
  have w142431 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (w778835 w.D q)) ≤ sc.T := by
    rw [w.w024311]; push_cast; rw [Real.log_pow]; exact w142431
  have w917241 : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
      w.w356504 P (w816080.depth sc m).n sc.τ E (fun _ => w.w623945 1 X) →
        dist (w.v040221 P x) (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
        dist (w.v040221 P x) (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |w530770 (w851296 (w.A.res P) X) (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E) - w850857 m a| ≤
          (w225675 x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (w816080.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.w467740 := hIn hP
    have w800729 := w745615 hc ha hq P hP
    have hm' : (P : ℕ) ^ (w816080.depth sc m).n ≤ q := by rw [hn]; exact w800729.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact w800729.1
    obtain ⟨Θ, _, _, E, w398590, dec, hinj, w089491, w515585, w587630⟩ := w947418.w086753 w hSp hX hm'
    have h1 := hQ E (w883580.Field.v690086.w564933.w390263 w w515585 (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have w141339 := w437595.w864521 w P (sc.ω.w899016 P hP) hA w089491
    rw [w839132 P hP, ← w962730 (w.A.res P) dec hinj (fun o i => E i o) w398590] at w141339
    have w286708 : Loc (fun o => dec ((fun i => E i o), w398590 o)) := w089491.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have w808564 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have w628694 := w545772 (w.A.res P) hX.1 w286708 w587630 hε2 hcard
    have w596599 := w569581 hT he he1 hε0 w808564
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at w141339 h1
    have hnc : w225675 cc ≤ w225675 x + sc.e := by
      have w631905 := dist_triangle cc (w.v040221 P x) 0
      have w860464 : dist cc (w.v040221 P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.v040221 P x) 0 = w225675 x := (w.w986725 hSp x).2
      calc w225675 cc = dist cc 0 := rfl
        _ ≤ dist cc (w.v040221 P x) + dist (w.v040221 P x) 0 := w631905
        _ ≤ sc.e + w225675 x := add_le_add w860464 hr.le
        _ = w225675 x + sc.e := add_comm _ _
    have habs := w357961.w903466.w366186 cc (w851296 (w.A.res P) X) (w851296 (w.A.res P) fun o => dec ((fun i => E i o), w398590 o))
    rw [w044525 cc, w044525 cc, w141339] at habs
    have hdist : dist (w851296 (w.A.res P) X) (w851296 (w.A.res P) fun o => dec ((fun i => E i o), w398590 o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := w628694
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have w190548 : 0 ≤ w225675 x + sc.e := by have := w603083 x; linarith
    calc _ ≤ w225675 cc * dist (w851296 (w.A.res P) X) (w851296 (w.A.res P) fun o => dec ((fun i => E i o), w398590 o)) := habs
      _ ≤ (w225675 x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg w190548
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt w404670.le
  have w659897 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have w941848 : 1 ≤ √sc.T := by linarith
  have w729097 : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, w659897]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [w369767.H hX, w.w024311, Nat.cast_pow, Real.log_pow]
  have w392273 : w225675 (w851296 w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [w761826 hX.1, hH]
  have w563214 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← w392273]; positivity
  have w671926 : 0 ≤ w225675 x := w603083 _
  have hA : w225675 x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [w430552, mul_le_mul_of_nonneg_right w113289 w404670.le, mul_self_lt_mul_self w404670.le hlt]
  have w646646 : 0 ≤ w850857 m a := by
    unfold w850857 w604244
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have w710385 : (w225675 x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (w225675 x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ w404670]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists _ hN (by norm_num)
  have hSp : P ∈ w.w467740 := hIn hP
  obtain ⟨E, h1, hE⟩ := w917241 P hP hQ
  have w822755 : w225675 (w851296 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [w761826 hX.1, hH]
  have w366749 : w225675 (w851296 (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [w822755]; exact w142431))
  have w418967 : w530770 x (w851296 w.W X) ≤ w530770 (w.v040221 P x) (w.v040221 P (w851296 w.W X)) := by
    rw [w.w374367 hSp, w.w374367 hSp]; exact w883580.Field.w507421.w191662 _ _ _
  rw [w.w936106 hSp hX.1, w044525 (w.v040221 P x)] at w418967
  have w399197 := w357961.w903466.w000746 (w851296 (w.A.res P) X) (w.v040221 P x)
    (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E)
  have w728137 : w225675 (w851296 (w.A.res P) X) * dist (w.v040221 P x) (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul w366749 h1 dist_nonneg (by positivity)
  have w987993 := abs_le.mp hE
  have w957859 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right w729097 he.le
  have w414016 : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left w414016 he.le
    linarith
  have w535042 : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have w305320 : w530770 x (w851296 w.W X) ≤ w850857 m a + sc.e * sc.T ^ 2 := by
    linarith only [w418967, w399197, w728137, w987993.2, w710385, w957859, w535042, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
      w.w356504 P (w816080.depth sc m).n sc.τ E (fun _ => w.w623945 1 X) →
        dist (w.v040221 P x) (w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.v040221 P x) (w.v040221 P (w851296 w.W X)) ≤ sc.e +
        √((w225675 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * w850857 m a +
          2 * ((w225675 x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (w225675 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * w850857 m a +
          2 * ((w225675 x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.w467740 := hIn hP
    obtain ⟨E, h1, hE⟩ := w917241 P hP hQ
    rw [w.w936106 hSp hX.1]
    set cc := w.v886128.v896483 P (w816080.depth sc m).n (fun i => a i.2) E with hcc
    have w206681 : w225675 (w851296 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [w761826 hX.1, hH]
    have hnc : w225675 cc ≤ w225675 x + sc.e := by
      have w631905 := dist_triangle cc (w.v040221 P x) 0
      have hr : w225675 (w.v040221 P x) = w225675 x := (w.w986725 hSp x).2
      have h2 : dist cc (w.v040221 P x) + dist (w.v040221 P x) 0 ≤ sc.e + w225675 x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : w225675 cc ≤ sc.e + w225675 x := w631905.trans h2
      linarith
    have hc0 := w603083 cc
    have w987993 := abs_le.mp hE
    have hcomm : w530770 cc (w851296 (w.A.res P) X) = w530770 (w851296 (w.A.res P) X) cc := w044525 _ _
    have w877104 : dist cc (w851296 (w.A.res P) X) ^ 2 = w225675 cc ^ 2 + w225675 (w851296 (w.A.res P) X) ^ 2 -
        2 * w530770 cc (w851296 (w.A.res P) X) := v758105 _ _
    have w502324 : dist cc (w851296 (w.A.res P) X) ^ 2 ≤ (w225675 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * w850857 m a + 2 * ((w225675 x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [w877104, w206681, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [w987993.1]
    refine ⟨?_, le_trans (sq_nonneg _) w502324⟩
    calc dist (w.v040221 P x) (w851296 (w.A.res P) X)
        ≤ dist (w.v040221 P x) cc + dist cc (w851296 (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le w502324)
  have hM := v052466.w953472.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have w221876 := (hcone P hP hQ).2
  have w775326 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact w142431
  have hFa := w443747 w hX.1 w941848 he w689903 w775326
  rw [hsq] at hFa
  have w513716 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have w892825 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.w284840 w251034
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.w809109 := le_trans w579870 w.w284840
  have w531659 := w883580.Field.v690086.w144253.w778542 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT w743664 he he1 sc.w659948 w513716 w892825
    (Real.sqrt_nonneg _) (by linarith only [w729097, hT]) hc0 w251034 w579870 w958299 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [w513716, w689903]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [w689903, w743664, hT]
  have w871604 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [w513716, w743664, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.w083655 w112085 hFa he hS1 hS2 hK0 sc.ω hIn hM w531659
  have w376869 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have w496678 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  rw [w376869, w392273] at key
  set ρ := (w225675 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * w850857 m a +
    2 * ((w225675 x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have w344415 := Real.sq_sqrt w221876
  have hs0 := Real.sqrt_nonneg ρ
  have w491647 : (w225675 x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have w004267 : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [w491647, w142431, w646646, w710385, w689903, hT]
  have w874173 : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt w004267
  have w354342 : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have w088121 : √ρ ^ 2 = w225675 x ^ 2 + 2 * (w225675 x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * w850857 m a + 2 * ((w225675 x + sc.e) * (4 * sc.e / sc.T)) := by rw [w344415, hρ]; ring
  have hb1 : w225675 x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right w874173 he.le
  have w604278 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have w807491 : w850857 m a - sc.e * sc.T ^ 2 ≤ w530770 x (w851296 w.W X) := by
    linarith only [key, w354342, w088121, hb1, hb2, w604278, w710385, hfin, w535042, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem w113616 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) {Ω v : ℕ} (w480260 : q = Ω * v) (w976298 : w668408 w sc m Ω) :
    w530770 (R.w293067 a q X) (w851296 w.W fun o => w847494 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst w480260
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨w251034, hIn, hn⟩ := w774467.v075138 ha
  have w532384 : ∀ τ, w849085 m (a τ) := by
    obtain ⟨-, -, g, -, -, w408410⟩ := ha
    exact fun τ => (w408410 τ).1
  have hx := w774467.w777609 R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.w487912
  have he := sc.w126749
  have w404670 : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists _ hM (by norm_num)
  have hSp : P ∈ w.w467740 := hIn hP
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  haveI : NeZero ((P : ℕ) ^ (w816080.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have w800729 := w745615 hc ha w976298 P hP
  obtain ⟨E, hE, w736808⟩ := w567369.w565813 w hSp (n := (w816080.depth sc m).n) hX
    (by rw [hn]; exact w800729.2)
  have w430404 : w.w356504 P (w816080.depth sc m).n (w816080.depth sc m).τ E (fun _ => w.w623945 1 X) :=
    w883580.Field.v690086.w564933.w390263 w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [w800729.1, sc.w282656])
  have h1 : dist (w.v040221 P (R.w293067 a (Ω * v) X)) (w.v886128.v896483 P (w816080.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E w430404
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact w532384 i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have w579418 := w376736.w327181 w P w134757 hA hE.1 w736808
  have w963259 : w851296 w.W (fun o => w847494 Ω (X o)) =
      w851296 w.W (fun ω => (w416953 w.D Ω v (X ω)).2) :=
    w715882 (fun ω ω' h => funext fun j => by
        rw [← w027441, ← w027441, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [w027441, w027441]; exact congrFun h j))
  rw [w963259]
  obtain ⟨-, hV, hUV⟩ := w666749 hX
  have w820612 : Loc fun ω => (w416953 w.D Ω v (X ω)).2 := hUV.2.1
  have w392273 : w225675 (w851296 (w.A.res P) fun ω => (w416953 w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [w761826 w820612, w369767.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have w165435 : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have w961853 : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have w008990 : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log w961853 w008990) (Nat.cast_nonneg _)) hq.2
  have w444788 : w225675 (w851296 (w.A.res P) fun ω => (w416953 w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [w392273]; exact w165435))
  have w941848 : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt w404670.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have w399197 := w357961.w903466.w000746 (w851296 (w.A.res P) fun ω => (w416953 w.D Ω v (X ω)).2)
    (w.v040221 P (R.w293067 a (Ω * v) X)) (w.v886128.v896483 P (w816080.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have w418967 : w530770 (R.w293067 a (Ω * v) X) (w851296 w.W fun ω => (w416953 w.D Ω v (X ω)).2) ≤
      w530770 (w.v040221 P (R.w293067 a (Ω * v) X)) (w.v040221 P (w851296 w.W fun ω => (w416953 w.D Ω v (X ω)).2)) := by
    rw [w.w374367 hSp, w.w374367 hSp]
    exact w883580.Field.w507421.w191662 _ _ _
  rw [w.w936106 hSp w820612, w044525 (w.v040221 P (R.w293067 a (Ω * v) X))] at w418967
  have w579870 := dist_nonneg (x := w.v040221 P (R.w293067 a (Ω * v) X))
    (y := w.v886128.v896483 P (w816080.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have w728137 : w225675 (w851296 (w.A.res P) fun ω => (w416953 w.D Ω v (X ω)).2) *
      dist (w.v040221 P (R.w293067 a (Ω * v) X)) (w.v886128.v896483 P (w816080.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul w444788 h1 w579870 (by positivity)
  have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end w920300.v476373.w224956
