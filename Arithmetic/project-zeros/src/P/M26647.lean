module

public import P.M28674
public import P.M20950
public import P.M59125
public import P.M10664
public import P.M98304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v426013

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

theorem w659873 (hH : w416668) (hT : w920300.v193216.w103517) (hF : w920300.Filter.w603929) :
    w665743.w226608 := by
  obtain ⟨w123429, C₁, hA⟩ := w050974 hH hT hF
  obtain ⟨w725714, C₃', w540411, hB⟩ := w096805 hH
  refine ⟨max w123429 w725714, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ w183792 hcp
  obtain ⟨w161341, w772833, w960469⟩ := w907028 hβ₀ w183792
  have w869705 : 0 < w558871 β₀ := by linarith
  obtain ⟨C, w821773, hA1⟩ := hA ce (le_of_max_le_left hce) (w558871 β₀) cp w869705 w960469 hcp
  have w652731 : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨w954241, w784561, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ w183792 w652731 (by linarith)
  obtain ⟨cm, w672386, w749115⟩ := w439975
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, w954241, by positivity, w652731, ?_⟩
  intro ϑ C' A'' cg w370961
  obtain ⟨A₁, h₁, hA₁, hh₁, w347809⟩ := hB1 ϑ C' A'' cg w370961
  obtain ⟨A', h₀', w577486, hA2⟩ := hA1 ϑ A₁ w370961 hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left w577486, ?_⟩
  intro a
  obtain ⟨w435247, w929975, w427030⟩ := hA2 a
  obtain ⟨w158012, w010438, w789047⟩ := w347809 (a + 2 + |w435247|)
  refine ⟨w158012, max w929975 w010438, ?_⟩
  intro B
  obtain ⟨xA, w848249⟩ := w427030 B
  obtain ⟨w625762, -, w503436⟩ := w789047 B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (w851196.w266089 (xA := xA) (w625762 := w625762) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) w370961 (lt_max_of_lt_left w577486 : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' w159927 hmn hcard w054873 w864594 hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, w463900, w084403, w714222, w177481, w887682, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have w355243 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have w820528 : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have w358774 : x ^ (-(a + 2 + |w435247|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg w435247])).trans hη₁
  have w333829 : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans w887682
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le w183792 2
  have w492019 : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (w084403.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w243926 : C ≤ n := w177481.trans hn₁
  obtain ⟨hs1, w344415, w874173, w122819⟩ := w851196.w255902 (n := (n : ℝ)) (l := Real.log x) w258206 (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, w344415, ?_⟩
  obtain ⟨hr1, w969986⟩ := w851196.w301639 hcp hn1 w159927 hmn (w084403.trans hn₁)
  have w367731 : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast w969986
  have w246520 : 1 ≤ Real.log x := by linarith
  have w295514 : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ w246520 (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, w874173]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, w171689, w221230, heqs, hseq, w313574, w456188⟩ :=
    w848249 x hxA η hη₁ w355243 n hn₁ hn₂ m w159927 hmn Λ f e₀ _ hcard w054873 w864594 hfm w874173 w122819 w295514
  haveI : Nonempty (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := w851196.w130891 (r := ⌊cp * m / 2⌋₊) hx2 hcard w171689 hmn hn1 hn₂
  have w491648 : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ w246520 (show 1 ≤ 3 by norm_num)
  have w797818 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left w491648 hnpos.le, mul_le_mul_of_nonneg_right w463900 hnpos.le, hseq, w874173]
  have w952271 : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have w017297 : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := w952271.trans w122819
  obtain ⟨w697054, M', w052785, hM', hNM, h2h, w856139, hW⟩ :=
    w503436 x hxB η w358774 w820528 n hn₁ hn₂ ⌊cp * m / 2⌋₊ (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (w083648 (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 w367731 hΦ hG' w797818 w017297 w221230 w313574
  have w662924 : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ w652731).1 (w714222.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, w809580 (w558871 β₀) ⌊cp * m / 2⌋₊ w697054, M', w137773 η (w558871 β₀) ⌊cp * m / 2⌋₊ w697054,
    w493548 η (w558871 β₀), w052785, hr1, w367731, ?_, hM', hNM, fun t k => w352092 _ _ _ _ t k,
    w484585 w458178 w869705.le w960469, w694326 w458178 w960469, w067616 w458178 w492019 w869705.le w960469,
    fun t k hk => w663940 w458178 w869705.le w772833 w960469 t k hk, ?_, w856139, ?_⟩
  · unfold w809580
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := w749115 hβ₀ w183792 w458178 w333829 w662924 h2h
  intro w sc h E ρ o ε lo U δ hS w626896
  have hSA : w665743.w864537 ce w929975 B x sc h := w924820 hx1 (le_max_left _ _) hS
  have hSB : w665743.w864537 ce w010438 B x sc h := w924820 hx1 (le_max_right _ _) hS
  obtain ⟨w657298, w390048⟩ := hW w sc h hSB w626896
  refine ⟨w657298, ?_⟩
  intro w076856 w052936 hρ hlo hU hε ho hδ hL
  subst hlo
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w337249 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670 _
  have hL' := w851196.w102257 (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have w936743 : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le w258206 (neg_le_neg (le_max_left _ _))
  have w699849 : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, w752278⟩ := w456188 w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA w626896 w076856 w052936 hρ le_rfl (by linarith)
    (Real.rpow_nonneg w404670 _) le_rfl (Real.rpow_nonneg hnpos.le _) w936743 (Real.rpow_nonneg hx0.le _) w699849 hL'
  have w804162 : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have w277825 : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w100275 : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := w851196.w114728 w258206 w243926 (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [w626896]]
  intro S w752278
  exact w390048 E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ w076856 w052936 le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) w804162 w277825 hζ w100275 w752278

end w920300.v468098.v426013
