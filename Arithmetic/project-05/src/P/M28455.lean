module
public import P.M85168
public import P.M89870
public import P.M87681
public import P.M08323
public import P.M25604
public import P.M80872

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w497665 (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (w394946 s.1, w580644 s.1 s.2.1, s.1 * (s.2.2 + 1))

def w378798 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => w293370 s.1 s.2.1 s.2.2
  | k + 1, s => max (w293370 s.1 s.2.1 s.2.2) (w378798 k (w497665 s))

def w199487 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => w717333 s.1 s.2.1 s.2.2
  | k + 1, s => max (w717333 s.1 s.2.1 s.2.2)
      (w199487 k (w497665 s) + w630223 (w394946 s.1) (w580644 s.1 s.2.1) +
        w124985 (w394946 s.1) (w580644 s.1 s.2.1 + s.2.1))

private theorem w109493 {f : ℚ[X]} (hf : f.Separable) (h0 : w303577 f = 0)
    {s : ℕ × ℕ × ℕ} (hs : w367886 f s.1 s.2.1) (D : ℕ) (hD : w293370 s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : w643302 F (1 / ((D : ℝ) + 1)) B) :
    w958199 F f (1 / ((s.2.2 : ℝ) + 1)) (B + w717333 s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := w530775 hf h0 hs
  refine w438440 hc hle hl hs s.2.2 F B (w429269 (by positivity) ?_ hB)
  have : (w293370 s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem w719547 (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : w303577 f ≤ k) (hs : w367886 f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : w643302 F (1 / ((w378798 k s : ℝ) + 1)) B) :
    w958199 F f (1 / ((s.2.2 : ℝ) + 1)) (B + w199487 k s) := by
  induction k generalizing s f with
  | zero => exact w109493 hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have w475855 : w717333 e H n ≤ w199487 (k + 1) (e, H, n) := le_max_left _ _
    have w489247 : w199487 k (w497665 (e, H, n)) + w630223 (w394946 e) (w580644 e H) +
        w124985 (w394946 e) (w580644 e H + H) ≤ w199487 (k + 1) (e, H, n) := le_max_right _ _
    have w429690 : w293370 e H n ≤ w378798 (k + 1) (e, H, n) := le_max_left _ _
    have w243310 : w378798 k (w497665 (e, H, n)) ≤ w378798 (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (w303577 f) with h0 | hpos
    · refine w818579 ?_ (w109493 (s := (e, H, n)) hf h0 hs _ w429690 F B hB)
      have : (w717333 e H n : ℝ) ≤ w199487 (k + 1) (e, H, n) := by exact_mod_cast w475855
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, w736210, hN, hfG, hps, hgs, w391614⟩ := w577439 hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, w701725, -⟩ := hs; omega
    have w119855 : 1 ≤ w580644 e H := hH.trans (w057277 e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, w917482, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at w917482
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : w643302 F (1 / ((w378798 k (w497665 (e, H, n)) : ℝ) + 1)) B := by
      refine w429269 (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (w378798 k (w497665 (e, H, n)) : ℝ) ≤ w378798 (k + 1) (e, H, n) := by
        exact_mod_cast w243310
      linarith
    have hlg := ih (w497665 (e, H, n)) g hg (by omega) (hgs.w671067 w119855) hBg
    have hε : 1 / (((w497665 (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have w110546 : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [w497665]
      push_cast
      nlinarith
    have w316566 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have w927429 : -log 2 ≤ B := w291459 F _ B (by positivity) hB
    have w726199 := w047427 hp1 hcomp w736210 hN hps hgs w391614 (by positivity) (Nat.cast_nonneg _) F B w927429
      (w800978 hε hlg)
    have w305340 : w367886 G (w394946 e) (w580644 e H + H) := (w391614.w671067 w119855).mono le_rfl (by omega)
    have hfq : w367886 f (w394946 e) (w580644 e H + H) := hs.mono (w783794 e) (by omega)
    have w524954 := w264701 w736210 hfG w305340 hfq (by positivity) w316566 F _
      (by have : (0 : ℝ) ≤ (w199487 k (w497665 (e, H, n)) : ℝ) + w630223 (w394946 e) (w580644 e H) :=
            by positivity
          linarith) w726199
    refine w818579 ?_ w524954
    have : ((w199487 k (w497665 (e, H, n)) + w630223 (w394946 e) (w580644 e H) +
        w124985 (w394946 e) (w580644 e H + H) : ℕ) : ℝ) ≤ w199487 (k + 1) (e, H, n) := by
      exact_mod_cast w489247
    push_cast at this
    linarith

end w387988
