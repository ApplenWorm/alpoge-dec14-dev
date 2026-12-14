import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w911098 : w729714 := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.w537204.w482450
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.w570199 β))
    by_cases h : β ∈ S.v259673
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.w570199 β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have w570428 := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, w630743, w367541, w030712, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.w570199 C e.1)
  have op : I.v801653.w224517 (S.w570199 C e.1) = S.v175610 C e none := I.head e
  have w456816 := (hc e).w570589.2 n1
  have w246440 : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt w456816).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp w246440
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have w322294 : (M.v955376 I sp p).par (S.w570199 C e.1) = M.par e.1 := hs.w570199 _
  have w978985 : (M.v955376 I sp p).par (I.v801653.w224517 (S.w570199 C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have w340883 : (M.v955376 I sp p).v (I.v801653.w224517 (S.w570199 C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.v129527 e.1, a ∈ (M.v955376 I sp p).ring hC (S.w570199 C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.v955376 I sp p).w506214.mpr hx)).1, h.2.1,
      w340883 ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.v955376 I sp p).ring hC (S.w570199 C e.1) :=
    fun e₀ h => (M.v955376 I sp p).w766522 hC hM'.tow398337 _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, w360801 M e.1 a → w360801 (M.v955376 I sp p) (S.w570199 C e.1) a := by
    rintro _ ⟨u, hu, v, w573381, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.w224517 e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ w456816.le)) (sub v w573381), ?_⟩
    rw [w322294, w978985, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, w079641⟩ := hm L Ω F t₀ hB X b _ _ hM' _ w570428
  have w130284 : ∀ e₀, b.1 e₀ ≤ 1 → (w360801 (M.v955376 I sp p) (S.w570199 C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.w576592 c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(w079641 _ ((M.v955376 I sp p).w766522 hC hM'.tow398337 _ h)).2, w322294, w340883, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, w573381, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : w360801 M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, w573381, by rw [e1]; ring⟩
    refine ⟨e₀, (w130284 e₀ h0).mp ?_, h2⟩
    convert w630743 _ _ h (w367541 _ (neg_mem (one_mem ((M.v955376 I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using w630743 _ _ (up _ h) ((w130284 e₀ (h0.trans (hc e).w570589.1.le)).mpr h0)

end w439130.w893729.Loc
