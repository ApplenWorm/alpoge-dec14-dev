module
public import P.M84485
public import P.M24525
public import P.M46406
public import P.M54223
public import P.M50762
import all P.M50762

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type}

private theorem w084521.w610170 (V : w084521 hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (w279872 : 0 ≤ C₀) (hC₀ : V.w946033 ≤ C₀) (w911698 : 0 ≤ c')
    (w637352 : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.w630835 * x) → s.w923518 Q ≤ Real.exp (c' * x))
    (w323533 : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.w095456 * s.β.d).factorial + (s.σ.w095456 * s.β.d : ℕ) * (2 * V.w630835 + d) ≤ c₁)
    (o : Ω) (pivot : Fin (w406514 s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩)
    (w657095 : Real.exp (δ * V.J o) ≤ V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (w785510 V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
  have w513829 : 1 ≤ V.J o := V.v207317 o
  have w340300 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).w985024
  have w605702 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.w885716 o i)]
    have h1 := V.w205103 o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.w946033 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, w094685, w821693, w790069, w155126, w447609⟩ :=
    hT.w922607.1 4 (V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) w657095
  have w004919 := w447609 C₀ w279872
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have w190203 : (0 : ℝ) < q := by exact_mod_cast w094685
  norm_num at w821693 w790069 w155126
  choose t w846707 w384587 htv using fun i => w795095 (F := (V.X o).F) (V.w885716 o i)
  have w307765 : (0 : ℝ) ≤ V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835 := by positivity
  have w119461 := w402100 w307765 (by positivity) (V.w451231 o)
  obtain ⟨U, w416294, w120466, w262376⟩ := (V.C o).w166473 (V.admissible o) hT (V.reduced o)
  choose w102783 w957624 using w262376
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.w095456 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.w095456 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine w120466.trans ?_
    calc Real.log (s.σ.w095456 * s.β.d).factorial + (s.σ.w095456 * s.β.d : ℕ) *
          (Real.log (V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835) + d * (V.X o).size)
        ≤ Real.log (s.σ.w095456 * s.β.d).factorial * (V.X o).size + (s.σ.w095456 * s.β.d : ℕ) *
          ((2 * V.w630835 + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have w969925 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast w416294)]
    exact hUc
  have w976878 : ∀ v : InfinitePlace (V.X o).F, ∃ T : w559672 s, (V.C o).w040397 (V.f o) T
      (T.v563462 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have w008990 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).w745650 hT (V.reduced o) w846707 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.w885716 o _) ?_
    · rw [inv_pow, map_inv₀, w008990, inv_mul_le_iff₀ (pow_pos w190203 _), mul_one]
      exact (w605702 i).trans w004919
    · rw [map_mul, w008990, v.map_natCast]
      have hd := w637352 _ _ w307765 hs (V.w451231 o)
      have hp := V.w885716 o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact w886704.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.w923518 (V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose w774379 w416952 using w976878
  refine ⟨{
      q := q
      U := U
      t := t
      w931462 := w102783
      w404215 := w774379
      q_pos := w094685
      w222319 := w416294
      w796742 := w846707
      w141350 := ?_
      w417486 := ?_
      w687456 := fun i => ?_
      w887930 := ?_
      w431075 := fun v a => ?_
      w409131 := fun l => w957624 l _ _ _ _
      w517418 := w416952 }⟩
  · have w376869 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ := w790069
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul w886704 (w605702 _)
            (V.w885716 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos w190203 8) w376869
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.w205103 o i
    have h3 : V.w946033 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := w384587 i
    nlinarith
  · linarith
  · have w573381 := (htv ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos w190203 _)]
    linarith [hmax a]

theorem w084521.w841495.w306839 (hG : w767388 G) (hs : s.w841495 b) (hd : d ≤ b)
    {V : w084521 hT s d Ω} (hV : V.w841495 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ w126701^[5] G b ∧ c ≤ w126701^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (w785510 V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.w095456 * s.β.d
  have hs0 : s.w841495 (G^[0] b) := hs
  have hs1 : s.w841495 (G^[1] b) := hs.mono (hG.w016201 1 b)
  have hn : n ≤ G^[4] b := hG.v904578 (hG.up (hs0.model.w292778 hG) (by norm_num)) (hG.v558824 3 hs.branch.degree)
  have hL : 2 * V.w630835 ≤ G^[1] b := by
    rw [two_mul]
    exact hG.v707039 (hG.v558824 0 hV.w630835) (hG.v558824 0 hV.w630835)
  have w233372 : 3 * b ≤ G^[5] b := hG.v904578 (hG.v764192 (i := 2) (by norm_num)) (hG.v558824 4 le_rfl)
  have w461203 : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.v707039 (hG.up (hG.v435866 hn) (by norm_num)) (hG.v904578 (hG.up hn (by norm_num)) w233372)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.w630835 + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.w630835 : ℝ) ≤ b := by exact_mod_cast hV.w630835
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.w630835 : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have w376869 : 8 * b * m ≤ G^[5] b :=
      hG.v904578 (hG.v904578 (hG.v764192 (i := 1) (by norm_num)) (hG.v558824 3 le_rfl)) (hG.v558824 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 w376869)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.v707039 (hG.v707039 (hG.v707039 (hG.v558824 41 le_rfl) (hG.up w461203 (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.v764192 (i := 41) (by norm_num))
  have w723954 : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ w126701^[5] G b := fun hi hx =>
    hG.w775925 (k := 1) (hG.w033403 hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    w723954 (by norm_num) (hG.v227764 hA), w723954 (by norm_num) hc, fun o pivot hmax w657095 => ?_⟩
  have h := V.w610170 (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.w946033
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.w202898 hG (c := 2 * V.w630835) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax w657095
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end w439130.w250134
