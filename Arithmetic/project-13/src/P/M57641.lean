import P.M89658
import P.M40766
import P.M65696

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)

namespace w369582

theorem w313747 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : w689164 α} (hx : x.v783589 q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem w246194 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (w713276 : q ≠ p) :
    IsUnit ((q : ℕ) : v608917 p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (w080701.w702044 p) p q).1 h
  exact w713276 ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end w369582

open w369582 in
theorem w168858 : w027746 := by
  intro w968613 w686176 w641850 w595100 w061185 w295837 w751383 congruence
    liouville reduction w490001 A T K s m Q' hK hT w313416 hQ hQ' M hM w159769
  have hN : K.w306008 := hK.num
  obtain ⟨w800729, hlen, hcard, -, w197654, w337813, w311686, w271420⟩ := w968613 T K s m hT hQ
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
  have w083861 : w370835 M ≤ K.Q * K.J :=
    w159769.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w710219) hN.w705503.le)
  obtain ⟨a, haM, w040236⟩ := w595100 K T.dep T.τ hK w800729 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM w083861
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := w686176 T a Q' M w197654 y e hK hQ' w337813 hcard hy
  obtain ⟨V⟩ := w061185 a hK w800729
  have w721173 : ∀ r ∈ T.rules, r.z ∈ w197654 ∧ a.w769482 r.ω := fun r hr =>
    ⟨w311686 r hr, w040236 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := w490001 T a V s m Q' M m₀ w197654 y e c hN hT w313416 hQ hM haM hy w721173 hc
    (w295837 a hN w800729 V) (w751383 a hN w800729 V) (congruence a hN w800729 V) (liouville a hN w800729 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := w439130.E.w816080.w763812.w395860 T s m hT
  let g : E.w541061.w588642 T → G.v995607 T.dep (T.ι → K.C → ℤ) :=
    G.v995607.map fun v : E.w541061.w300491 T => c v.1
  have w112801 : ∀ x ∈ (E.w541061.w395860 T s).map (fun x => x.map g), x.v783589 a.v364617 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact w689164.v783589.v011456 (q := fun i => a.v364617 (g i)) (fun i hi => (w689164.w902125 _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have w240261 : (((E.w541061.w395860 T s).map fun x => x.map g).map w756867).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (w756867 ∘ fun x : w689164 (E.w541061.w588642 T) => x.map g) = w756867 :=
      funext fun x => w935253 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, w755951, w158248, w551916, w022361, E', w745764, w418967⟩ :=
    reduction a hN w800729 V ((E.w541061.w395860 T s).map fun x => x.map g) M w112801 w240261 hM w083861 m₀ hc.ne.1
      hc.ne.2
  have w396826 : IsUnit (((a.q : ℕ) : ℕ) : v608917 P.1) :=
    w246194 a.q.2 fun h => w158248 (Subtype.ext h.symm)
  obtain ⟨w, w631577, w107972⟩ :=
    w641850 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : v608917 P.1) ^ a.w892880 l) w755951 w745764 fun l =>
      w022361.mul (w396826.pow _)
  have hσ := hN.w861241
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.v163401 P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, w536022 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => w158248 (Subtype.ext h), w551916,
    ?_, w745764, w631577, ?_, ?_, ?_⟩
  · rw [v479324.w306008.w886234]
    exact K.S.cont P w755951
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast w710219
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.w189020 (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.w571296
    linarith [hσ.1, hN.w955518]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.w815583.le (by linarith [hσ.2, hN.w885716]) 3
      _ ≤ _ := (hN.w247121 P w755951).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ w197654, ∀ l, P.2 m₀ * ((a.q : ℕ) : v608917 P.1) ^ a.w892880 l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v w573381 l
      rw [hc.val v w573381 l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have w669174 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have w829658 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.w654653 4) (by positivity), w669174]
      have w033666 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [w033666]
      nlinarith [mul_le_mul_of_nonneg_left w829658 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := w418967 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [w935253] at h1
    have h2 : (x.map g).eval (fun i => w411932 K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.v995607.map fun v : E.w541061.w300491 T => y' v.1)).eval
          (w130487 (K.S.ξ P.1) E' w K.sig) := by
      rw [w689164.v803917, w689164.v803917]
      exact w313747 (w271420 x hx) fun i hi => (w107972 (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end w439130.w906888.w682013.v992012
