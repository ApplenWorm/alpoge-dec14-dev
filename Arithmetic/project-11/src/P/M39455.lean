import P.M09776
import P.M98938
import P.M61457
import P.M99090
import P.M70656
import P.M15248
import P.M92248
import P.M20073
import P.M29632
import P.M44105
import P.M04019
import P.M56484
import P.M64596
import P.M59619
import P.M71008
import P.M52671
import P.M58801

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 w903466 w439130.E
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)

def w991226 (T : w673368) (s : w560388.w816080) (m Q : ℕ) (J : ℝ) (𝒲 : List (w689164 (w541061.w588642 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → w439130.v023688 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w439130.E.w077423 T Q J q y e →
    ∃ L : w541061.w182208 T s m (fun v l => w439130.v023688 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w075803.w745122 W T.n) (σ : ℝ)
          (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧
          w080701.w369767 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w439130.E.w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.w784696 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : v746865} {d : v622112 A} {T : w673368} {s : w560388.w816080} {m Q' : ℕ} {𝒲 : List (w689164 (w541061.w588642 T))}

theorem w753056 (K : w403962.w816080.w444176 d T.n) (hK : K.w141924) (hT : w541061.v724991 T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.v783589 (w541061.w588642.v364617 T m)) (hsum : (𝒲.map w756867).sum ≤ 35 * m ^ 3) :
    w991226 T s m Q' K.J 𝒲 := by
  have hN : K.w919035 := hK.w322204
  obtain ⟨w800729, hlen, -⟩ := w403962.w816080.w062109 (K := K) (w510588 hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.w098071
    norm_num [h0] at this
  have w710219 : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM w159769
  have w262441 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (w403962.w188585 w159769).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast w710219) hN.w705503.le))
  obtain ⟨a, haM, w040236⟩ := hK.w839287 w800729 (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM w262441
  refine ⟨a.q, a.q.2, haM, (hN.w599225 a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := w403962.w816080.w193822 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.w154611 hK w800729
  obtain ⟨L, hL⟩ := V.w291609 T s m Q' y e hK (w510588 hT) hQ hQ' hy fun r hr =>
    w040236 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨w144041 L, ?_⟩
  let g : w541061.w588642 T → G.v995607 T.dep (T.ι → ℤ) :=
    G.v995607.map fun v : w541061.w300491 T => w403962.w816080.w374670 a.q a.w734448 y e v.1
  have w112801 : ∀ x ∈ 𝒲.map (·.map g), x.v783589 a.w736792 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact w689164.v783589.v011456 (q := fun i => a.w736792 (g i)) (fun i hi => (w689164.w902125 _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have w240261 : ((𝒲.map (·.map g)).map w756867).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, w935253, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, w755951, w158248, w551916, E, hE, w418967⟩ :=
    V.w756131 hN w800729 (𝒲.map (·.map g)) M w112801 w240261 hM w262441
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => w158248 (Subtype.ext hq.symm)
  have hσ := hN.w797536
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.w530544 P, K.w338779,
    w403962.w816080.w900112 a.q a.w734448 0 E, ?_, ?_,
    w403962.w816080.w564372 a.w734448 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact w158248 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact w551916 hd
  · rw [hN.w877700]
    exact K.level.isExact P w755951
  · have h2 : 100 * (K.Q : ℝ) ≤ K.w014017 := by
      simpa using (hN.w473987 (i := 1) (j := 60) (by norm_num)).trans hN.w212723
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast w710219
    linarith [hσ.1, hN.w955518]
  · calc K.w338779 ^ 3 ≤ K.w014017 ^ 3 :=
          pow_le_pow_left₀ hN.w604020.le (by linarith [hσ.2, hN.w355061]) 3
      _ ≤ _ := (hN.w599225 P w755951).1
  · intro y' hy' x hx
    have w462571 : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.v099498 T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (w403962.w816080.w900112 a.q a.w734448 0 E) =
          w403962.w816080.w900112 a.q a.w734448 (w403962.w816080.w374670 a.q a.w734448 y e v) E :=
      fun v => w403962.w816080.w826137 a.w734448 _ E hunit _ fun l =>
        w462571 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have w669174 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have w829658 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.w108856 4) (by positivity), w669174]
      nlinarith [mul_le_mul_of_nonneg_left w829658 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (w418967 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E) =
        (x.map (G.v995607.map fun v : w541061.w300491 T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.w616971 (K.level.w530544 P) (w403962.w816080.w900112 a.q a.w734448 0 E) K.w338779) := by
      rw [w689164.v803917, w689164.v803917]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.w530544 P F (G.wt T.dep i.s i.t)).step (i.β * K.w338779))
        (hfr i.y.1).symm
    rw [w935253] at hb
    have hL' : w919496.val (x.eval (w144041 L).val) =
        w919496.val ((x.map g).eval V.w130487) := hL x
    rwa [hL', ← h2]

theorem w363199 {S : w403962.w361980 d T.n} {b C : ℕ} {J t : ℝ} (pre : w403962.w816080.w062365 S b C J t (100 * m ^ 3))
    (hT : w541061.v724991 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.v783589 (w541061.w588642.v364617 T m))
    (hsum : (𝒲.map w756867).sum ≤ 35 * m ^ 3) : w991226 T s m Q' J 𝒲 :=
  w753056 (w403962.w816080.w942212 S b J t (100 * m ^ 3))
    ⟨pre.w322204, pre.w566949, pre.w445529, pre.w824416⟩
    hT rfl tol hw hsum

end w439130.w873140
