import P.M51151

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem w981861 (q : ℝ) (n m : ℕ) (h : q * n = m) : v836415 q ^ n = (1 / 2) ^ m := by
  rw [v836415, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem w833992 (q : ℝ) : 0 < v836415 q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [w972389 K t]
local notation "A" => w321541 K t
local notation "T" => v594492 K t
def v035323.v753664 (R : v035323 K t) (L : List (ℕ × A)) : Prop :=
  R.w767388 1 (fun _ => 1) ∧ R.w767388 1 R.T ∧ L.Forall fun q => R.w767388 q.1 fun x => R.ρ x q.2
def w586492 (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure v479324 where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  w507285 : w354531 1 x
  w858857 : w354531 1 z
  w002764 : w354531 2 x'
  gt' : w354531 2 t'
  w236694 : w354531 2 z'
  gp : w354531 2 p
  w776349 : w354531 2 (T * x' - x * t')
  w438494 : w354531 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  w265577 : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : o153732 (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => w354531 q.1 q.2) → ∃ R : v035323 K t, R.v753664 L
  w247121 : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => w354531 q.1 q.2) → w915899 π → o153732 (2 : A) ≤ o153732 (μ ^ 4) →
    o153732 (z - 1) ≤ o153732 μ → o153732 (x - T) ≤ o153732 μ → o153732 (2 * μ ^ 2) < o153732 π → w354531 3 y₀ → w354531 3 y₁ →
    o153732 (w586492 x z * p - π * s - T ^ 7 * y₀ - y₁) < o153732 π → ∃ R : v035323 K t, R.v753664 L ∧ ∃ y y', R.w767388 3 y ∧ R.w767388 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def w926945 (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem w982639 (L : List (ℕ × A)) : (w926945 L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.w994966 {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.w077896 (w926945 L)) (hL : L.Forall fun q => w354531 q.1 q.2) :
    ∃ o, (Φ.v040221 o).v753664 L := by
  have o : Φ.w767388 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (w176095.mono w176095.v122109 zero_le_one) (w351345 w688735.le)
  refine ⟨o, (Frame.w767388.v040221 o o).congr fun x => w499298.symm,
    Frame.w767388.v040221 o (h (1, t) (Or.inl (Or.inr rfl)) w176095.v594492 (w351345 w746692)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.w767388.v040221 o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (w351345 q.2.2))

namespace v479324
variable (C : v479324 K t)
include C
theorem w570428 : o153732 (2 : A) = 1 / 2 := w534279.trans C.h2
theorem w185156 : (2 : A) ≠ 0 := w731569 (by rw [C.w570428]; norm_num)
theorem v641011 : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.w265577
theorem w814908 {y y' : A} (hy : w354531 3 y) (hy' : w354531 3 y') : max (o153732 y) (o153732 y') ≤ o153732 (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := w334567 y y'
  have c0 : c ≠ 0 := w731569 (((w267802 _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, w884060⟩ := hc.v375454 ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, w093565⟩ := hc.v375454 ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨w884060 _ hy, w093565 _ hy'⟩
  have h3 : o153732 (T ^ 7 * u + u') < 1 := hc.w815567 (((congrArg o153732 (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := w265480.v665726 (j := 3) (y := R.ρ v u') (R.w225942 v) (w265480.w139014 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.v269580 c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.v269580 c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem w942977 {π s y y' : A} (hπ : w915899 π) (hy : w354531 3 y) (hy' : w354531 3 y') (h : o153732 (π * s - (T ^ 7 * y + y')) < o153732 π) :
    ∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.w814908 hy hy').trans ((congrArg o153732 (by ring)).trans_le (w761099 (w597236 π s) h.le))
  obtain ⟨u, rfl, -, w884060⟩ := hπ.v375454 ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, w093565⟩ := hπ.v375454 ((le_max_right _ _).trans h1)
  refine ⟨u, u', w884060 _ hy, w093565 _ hy', fun R v => ?_⟩
  have := R.z (hπ.w815567 (g := s - (T ^ 7 * u + u')) ((congrArg o153732 (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem w202979 {π s y y' : A} (hπ : w915899 π) (hy : w354531 3 y) (hy' : w354531 3 y')
    (h : o153732 ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < o153732 π) :
    ∃ u u', w354531 3 u ∧ w354531 3 u' ∧ ∀ (R : v035323 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.w942977 (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.w858857.mul C.w776349).v480196).v121055 hy) ((C.w507285.mul C.w236694).v121055 hy') ?_
  rw [← w534527]; exact (congrArg o153732 (by rw [C.v641011]; ring)).trans_lt h
theorem v959090 {u g : A} (h : ∀ (R : v035323 K t) v, R.ρ v u ≠ 0) : o153732 (u * g) = o153732 g := by
  refine le_antisymm (w553154 u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := w407853 g
  have c0 : c ≠ 0 := w731569 (((w267802 _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.v375454 e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : o153732 (u * r) < 1 := hc.w815567 (((congrArg o153732 (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.v269580 c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end v479324
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem v232698.v413562 (h : v232698 D a la) (i : Fin 4) : a i ∈ w176095 K (a 1) 1 := fun u hu => by
  have := h.w782589 u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem v232698.v424036 (h : v232698 D a la) (i j : Fin 4) : w837989 D a la i j ∈ w176095 K (a 1) 2 := w176095.v964276 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.w333840.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.v413562 i u hu
  have e : v132842 D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [v132842, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem w131981.v761929 (h : w131981 D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.w077896 G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ w176095 K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem w131981.w795022 (h : w131981 D a la) : w972389 K (a 1) := (h.v761929 ∅ Set.finite_empty).choose.w795022
theorem w131981.v627290 [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : w131981 D a la) [w972389 K (a 1)] :
    ∃ C : v479324 K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = w837989 D a la 0 2 ∧ (C.z' : F) = w837989 D a la 2 3 ∧
      ((v594492 K (a 1) * C.x' - C.x * C.t' : w321541 K (a 1)) : F) = w837989 D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * w837989 D a la i 3 - a i * w837989 D a la j 3 = w837989 D a la i j := fun i j => by
    simp only [w837989, v132842, hs.one, Derivation.map_one_eq_zero]; ring
  have w734877 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.w333840.eq
  let X : Fin 4 → w321541 K (a 1) := fun i => ⟨a i, (hs.le i i).1.w743370⟩
  let P : Fin 4 → Fin 4 → w321541 K (a 1) := fun i j => ⟨w837989 D a la i j, (hs.le i j).2.w743370⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.v413562 0, hs.v413562 2, hs.v424036 0 3, hs.v424036 1 3,
    hs.v424036 2 3, hs.v424036 0 2, ?_, ?_, Subtype.ext w734877, Subtype.ext ?_, hs.speed.v885041 h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.v424036 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.v424036 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * w837989 D a la 0 3 = a 1 ^ 7 * w837989 D a la 1 3 + a 2 ^ 7 * w837989 D a la 2 3
    have := congrArg D w734877
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [w837989, v132842, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.v761929 _ (w982639 L)
    obtain ⟨o, b⟩ := Frame.w994966 hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 w066881 w894543 w258653 g1 g2 w743280
    have w597550 : o153732 π = ‖c‖ := by rw [o153732, hc, w458825]
    have p0 : 0 < ‖c‖ := ((w267802 _).trans_lt w743280).trans_eq w597550
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (w586492 (X 0) (X 2) * P 0 2 - π * s - v594492 K (a 1) ^ 7 * y₀ - y₁ : w321541 K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        w837989 D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, w221971]
      linear_combination (-w837989 D a la 0 2 / 2) * w734877
    rw [w627039, w534279, h2] at m1
    rw [(w915899.v284890 2).w922447, w627039, w534279, w597550] at w258653
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (w926945 L) (o153732 μ) (-1) c y₀ y₁ (w982639 L)
      (le_of_pow_le_pow_left₀ four_ne_zero (w267802 _) (by rw [w981861 _ 4 1 (by norm_num), pow_one]; exact m1))
      (w240676 _) (w351345 w066881) (w351345 w894543) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (w351345 (by rw [e, ← w597550, ← hc]; exact ad w743280.le (w597236 π s)))
    obtain ⟨o, b⟩ := Frame.w994966 hΦ hL
    refine ⟨_, b, _, _, Frame.w767388.v040221 o h3, Frame.w767388.v040221 o h4, fun v => ?_⟩
    have w747348 := Φ.le v (v594492 K (a 1) ^ 7)
    rw [v035323.T, ← map_pow]
    refine ((w625997 (Φ.le v s) (Valuation.map_add_le _ (v908994 w747348 (h3.le v)) (h4.le v))).2 ?_).trans
      ((w571952 (v908994 w747348 (h3.le v)) (h4.le v)).trans (congrArg (· + _) (w485818 w747348 (h3.le v))))
    have w583709 := w575303.1 (show v885041 K (a 1) (_ / ι c) < 1 by rw [w391320, div_lt_one p0, ← w597550]; exact w743280) _ (Φ.w290733 v)
    have w462446 := Valuation.map_sub_lt _ (h5 v) w583709
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at w462446
    convert w462446 using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end w439130.w208215
