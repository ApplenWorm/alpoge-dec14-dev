import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)

theorem w188585 {M : ℤ} {c : ℝ} (h : w439130.v023688 M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (w439130.v023688 M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem w011823 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem w168858 : w027746 := by
  intro w763812 w968613 w686176 w641850 w595100 w061185 w295837 w751383 congruence
    liouville reduction w490001
  intro A d T K s m Q' hK hT hQ hQ'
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
  obtain ⟨hw, hsum, -⟩ := w763812.w395860 T s m hT
  let g : w541061.w588642 T → G.v995607 T.dep (T.ι → ℤ) :=
    G.v995607.map fun v : w541061.w300491 T => w136368 a.q a.w892880 y e v.1
  have w112801 : ∀ x ∈ (w541061.w395860 T s).map (fun x => x.map g), x.v783589 a.v364617 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact w689164.v783589.v011456 (q := fun i => a.v364617 (g i)) (fun i hi => (w689164.w902125 _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have w240261 : (((w541061.w395860 T s).map fun x => x.map g).map w756867).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (w756867 ∘ fun x : w689164 (w541061.w588642 T) => x.map g) = w756867 := funext fun x => w935253 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, w755951, w158248, w551916, E', w745764, w418967⟩ :=
    reduction a hN w800729 V ((w541061.w395860 T s).map fun x => x.map g) M w112801 w240261 hM w262441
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

end w439130.E.w816080
