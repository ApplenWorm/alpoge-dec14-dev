import P.M94494

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v307400 w439130.E.w816080
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)

open w541061 in
def w991226 (T : w673368) (s : w560388.w816080) (m Q : ℕ) (J : ℝ) (𝒲 : List (w689164 (w588642 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → w439130.v023688 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w439130.E.w077423 T Q J q y e →
    ∃ L : w182208 T s m (fun v l => w439130.v023688 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w075803.w745122 W T.n) (σ : ℝ)
          (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧
          w080701.w369767 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w439130.E.w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.w784696 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : v746865} {d : v622112 A} {T : w673368} {s : w560388.w816080} {m Q' : ℕ} {𝒲 : List (w689164 (w541061.w588642 T))}

theorem w753056 (K : v479324 d T.n) (hK : K.Std) (hT : w541061.v724991 T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.v783589 (w541061.w588642.v364617 T m)) (hsum : (𝒲.map w756867).sum ≤ 35 * m ^ 3) :
    w991226 T s m Q' K.J 𝒲 := by
  have w223887 : w357589 := w652370.w223887 w763812
  have w806775 : w749415 := w652370.w806775 w763812 w223887
  have w693471 : w447936 := w652370.w693471 w763812
  have w400779 : w035077 := w652370.w400779 w763812 w223887
  have w433432 : w511673 := w652370.w433432 w763812
  have w679892 : w584462 := w652370.w679892 w763812
  have w257786 : w451254 := w652370.w257786 w763812 w679892
  have w345452 : w056097 := w652370.w345452 w763812
  have w868444 : w473098 := w652370.w868444 w763812 w806775 w693471 w400779
  have upperBound : v549297 := w652370.upperBound w763812
  have w190135 : w040720 := w652370.w190135 w763812
  have w850199 : w920055 := w652370.w850199 w763812
  have w497169 : w094936 := w652370.w497169 w763812 w850199
  have w514295 : w976163 := w652370.w514295 w763812 w850199
  have w322754 : w170012 := w652370.w322754 w763812 w850199 w514295
  have w915770 : w826191 := w652370.w915770 w763812 w850199 w806775
  have w664530 : w097616 := w652370.w664530 w763812 w850199 w223887 w868444
  have w572488 : w033646 := w652370.w572488 w763812 w850199 w345452
  have w680446 : w969002 := w652370.w680446 w763812 w850199 w514295 w806775 w693471 w400779 w345452 w572488
  have w187365 : w608936 := w652370.w187365 w763812 w850199 w497169 w693471
  have w706993 : w983002 := w652370.w706993 w763812 w680446
  have w623706 : w666924 := w652370.w623706 w763812 w223887 w680446 w187365 w706993
  have w930478 : w518398 := w652370.w930478 w763812 w850199 w514295 w322754 w806775 w693471 w400779
  have w384570 : w817415 := w652370.w384570 w763812 w850199 w497169 w433432 w680446
  have w235250 : w310860 := w652370.w235250 w763812 w850199 w514295 w806775 w693471 w400779
  have w577953 : w752900 := w652370.w577953 w763812 w850199 w806775 w693471 w400779 w679892
  have w430959 : w986850 := w652370.w430959 w763812 w850199 w497169 w433432
  have w476028 : w399013 := w652370.w476028 w763812
  have w641850 : w167966 := w652370.w641850 w763812
  have w174446 : w815743 := w652370.w174446 w763812 w641850
  have w343190 : w505454 := w652370.w343190 w763812 w850199 w514295 w223887 w806775 w693471 w400779
  have w190585 : w600893 := w652370.w190585 w763812 w223887 w806775
  have w061185 : w195148 := w652370.w061185 w763812 w850199 w514295 w806775 w693471 w400779 w223887 w190585
  have w678402 : w973191 := w652370.w678402 w763812 w514295 w223887 w641850
  have w267716 : w899548 := w652370.w267716 w763812
  have w855470 : w977764 := w652370.w855470 w763812 w850199 w693471 w267716
  have w791201 : w610055 := w652370.w791201 w763812 w806775 w257786 w678402 w267716
  have w907312 : w609265 := w652370.w907312 w763812 w174446 w855470 w791201
  have w060396 : w332726 := w652370.w060396 w763812 w223887 w806775 w907312 upperBound
  have corner : v363350 := w652370.corner w763812 w850199 w806775 w693471 w400779
  have w295837 : w188647 := w652370.w295837 w763812 w223887 w476028 w907312
  have w751383 : w862060 := w652370.w751383 w763812 w855470 w791201
  have congruence : v567216 := w652370.congruence w763812 w850199 w514295 w223887 w806775 w257786 w343190 w678402 w855470 w791201
  have liouville : Liouville := w652370.liouville w763812 w850199 w806775 w257786 w693471 w400779 w190135 w907312 w060396 corner
  have reduction : v760493 := w652370.reduction w763812 w850199 w693471 w855470 w791201
  have w968613 : w650215 := w652370.w968613 w763812
  have w686176 : w110496 := w652370.w686176 w763812
  have w490001 : w470420 := w652370.w490001 w763812 w968613 w686176
  have w595100 : w734734 := w361173 w850199 w915770 w664530 w680446 w623706 w930478
    w384570 w235250 w577953 w430959
  have hN : K.w306008 := hK.num
  obtain ⟨w800729, hlen, -⟩ := w968613 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.w098071
      rw [h0] at h
      norm_num at h
    · exact h0
  have w710219 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM w159769
  have w262441 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (w188585 w159769).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast w710219) hN.w705503.le))
  obtain ⟨a, haM, w040236⟩ := w595100 K T.dep T.τ hK w800729 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM w262441
  refine ⟨a.q, a.q.2, haM, (hN.w247121 a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := w686176 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := w061185 a hK w800729
  have w721173 : ∀ r ∈ T.rules, a.w769482 r.ω := fun r hr =>
    w040236 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := w490001 T a V s m Q' y e hN hT hQ hQ' hy w721173 (w295837 a hN w800729 V)
    (w751383 a hN w800729 V) (congruence a hK w800729 V) (liouville a hN w800729 V)
  refine ⟨L, ?_⟩
  let g : w541061.w588642 T → G.v995607 T.dep (T.ι → ℤ) :=
    G.v995607.map fun v : w541061.w300491 T => w136368 a.q a.w892880 y e v.1
  have w112801 : ∀ x ∈ 𝒲.map (fun x => x.map g), x.v783589 a.v364617 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact w689164.v783589.v011456 (q := fun i => a.v364617 (g i)) (fun i hi => (w689164.w902125 _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have w240261 : ((𝒲.map fun x => x.map g).map w756867).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (w756867 ∘ fun x : w689164 (w541061.w588642 T) => x.map g) = w756867 := funext fun x => w935253 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, w755951, w158248, w551916, E', w745764, w418967⟩ :=
    reduction a hN w800729 V (𝒲.map fun x => x.map g) M w112801 w240261 hM w262441
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => w158248 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.w861241
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, w565990 a.q a.w892880 0 E',
    ?_, ?_, (w641850 ((P : ℕ) ^ T.n) a.q a.w892880 0 E' hunit).1 w745764, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact w158248 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact w551916 h
  · rw [hN.w886234]
    exact K.S.exact P w755951
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast w710219
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.w189020 (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.w571296
    linarith [hσ.1, hN.w955518]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.w815583.le (by linarith [hσ.2, hN.w885716]) 3
      _ ≤ _ := (hN.w247121 P w755951).1
  · intro y' hy'
    have hfr : ∀ v, G.v099498 T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (w565990 a.q a.w892880 0 E') =
        w565990 a.q a.w892880 (w136368 a.q a.w892880 y e v) E' := fun v =>
      (w641850 ((P : ℕ) ^ T.n) a.q a.w892880 (w136368 a.q a.w892880 y e v) E' hunit).2 _ fun l =>
        w011823 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have w669174 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have w829658 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.w654653 4) (by positivity), w669174]
      have w033666 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [w033666]
      nlinarith [mul_le_mul_of_nonneg_left w829658 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := w418967 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [w935253] at h1
    have h2 : (x.map g).eval (fun i => a.w411932 i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.v995607.map fun v : w541061.w300491 T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.w616971 (K.S.ζ' P) (w565990 a.q a.w892880 0 E') K.sig) := by
      rw [w689164.v803917, w689164.v803917]
      congr 1
      funext i
      show (K.S.ζ' P (w565990 a.q a.w892880 (w136368 a.q a.w892880 y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.v099498 T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (w565990 a.q a.w892880 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem w363199 {S : w143928 d T.n} {b C : ℕ} {J t : ℝ} (pre : v930451 S b C J t (100 * m ^ 3))
    (hT : w541061.v724991 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.v783589 (w541061.w588642.v364617 T m))
    (hsum : (𝒲.map w756867).sum ≤ 35 * m ^ 3) : w991226 T s m Q' J 𝒲 :=
  have w483221 : w614892 := w652370.w814129 w763812
  have w992543 : w514786 := w652370.w758559 w763812 w483221
  w753056 (w997149 S b J t (100 * m ^ 3)) ⟨w992543 _ _ _ _ _ _ pre, w652370.w634836 w763812 w483221 w992543 _ _ _ _ _ _ pre,
    w652370.w667653 w763812 w483221 w992543 _ _ _ _ _ _ pre, w652370.w632069 w763812 w483221 w992543 _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end w439130.w873140
