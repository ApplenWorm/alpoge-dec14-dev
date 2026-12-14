import P.M97191
import P.M73054
import P.M59609
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial _root_.NumberField w439130

def w135238 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * w898457 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem w874927 {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → w763284 d (w549288 N q d (w818331 N t)) (w813276 N q d (w818331 N t))
      (w907265 N q t + 1) (d + 1) (5 * w898457 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : w930208) (hP : w252514) (hD : w194353) (hF : w135572 cF) (hA : w950044) :
    w592876 fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd w139207 hB T w254510 w461042 y hy c a J hc w005232 w908846 w158765 w463900 w364251 w240261 w472461 hvol w513829
      ξ hξ w573418
  by_contra hcon
  push_neg at hcon
  have w110546 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨w916902, hcR, hdk, w062960, hgk, w795580⟩ := hP N q d t u hN w110546
  obtain ⟨hD0, hD1⟩ := hD F q N w139207
  have w532320 : 0 < w898457 N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * w758976 w139207 := ⟨_, rfl⟩
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have w420040 : (1 : ℝ) ≤ w758976 w139207 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * w758976 w139207 ≤ J := by
    simp only [← hQ] at w513829
    push_cast at w513829
    exact w513829
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * w758976 w139207 =
      Q * o + Q * w758976 w139207 + o + w758976 w139207 := by rw [ho]; ring
  have w116903 : 0 ≤ o := by rw [ho]; positivity
  have w261472 : (Q : ℝ) ≤ Q * w758976 w139207 := le_mul_of_one_le_right w307765 w420040
  have w946606 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * w758976 w139207 := mul_le_mul_of_nonneg_left
      hD1 w307765
  have hsum : (Q : ℝ) * o + Q * w758976 w139207 + o + w758976 w139207 ≤ J := e1 ▸ hJ'
  have w212804 : 0 ≤ (Q : ℝ) * w758976 w139207 := mul_nonneg w307765 (by linarith only [w420040])
  have w277335 : 0 ≤ (Q : ℝ) * o := mul_nonneg w307765 w116903
  have w070215 : (Q : ℝ) * o ≤ J := by linarith only [hsum, w212804, w116903, w420040]
  have w417636 : (Q : ℝ) ≤ J := by linarith only [hsum, w261472, w277335, w116903, w420040]
  have w227209 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, w946606, w277335, w116903, w420040]
  have w001524 : o ≤ J := by linarith only [hsum, w277335, w212804, w420040]
  obtain ⟨z, w546357, M, M₀, w403562, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd w139207 hB T w254510 w461042 y hy c a J hc w005232 w908846 w158765 w463900 w364251 w240261 w472461 hvol (ho ▸
        w001524) ξ hξ w573418 hcon
  rw [← ho] at fd
  have w731079 := hO N q d t u hN w110546
  rw [← hQ] at w731079
  obtain ⟨p, hp, σ, w729626, hkp, hσ, w225853⟩ := hW d (w549288 N q d (w818331 N t)) (w813276 N q d (w818331 N
      t)) (w907265 N q t + 1) (d + 1) (w898457 N q d t u) Q Q
    w532320 w731079 F hd J z (w313563 N q d t (𝓞 F) w139207 w546357 M M₀ w403562 j₁ j₂) w248012 (w765310 N q d t u)
    (w183004 N q d t c' h') (w311434 N q d t u h') (w031564 z w139207 M M₀) w417636 w227209 (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨w795580 _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) w307765).trans w070215, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.w031609 j (by omega)).1, (fd.w031609 j (by omega)).2.1,
      (fd.w031609 j (by omega)).2.2⟩) fd.ne fd.small
  have w069117 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ w031564 z w139207 M M₀) → False := fun h1 h2 => w729626 (h1.trans h2)
  have w686072 : ¬ (p : ℤ) ∣ M := fun h => w069117 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have w292206 : ¬ (p : ℤ) ∣ M₀ := fun h => w069117 h ((dvd_mul_left _ _).mul_right _)
  have w557112 : ∀ i f, (σ i (w139207 f).det).coeff 0 ≠ 0 := fun i f =>
    v896959.v706051 (hσ (w139207 f).det) (fun h => w069117 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN w110546 p hkp (𝓞 F) σ w139207 w546357 M M₀ w403562 j₁ j₂ fd.w837950 fd.w833129 w686072
      w292206 w557112
    c' h' fd.w246440 fd.hb
  have hz := w225853 _ hmem
  have up := v896959.v706051 (hσ (z w549288.v034202)) (fun h => w069117 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have w924294 := v896959.v706051 (hσ (z w549288.g)) (fun h => w069117 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have w916319 := v896959.v706051 (hσ (z w549288.v337716)) (fun h => w069117 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, v896959.w523075] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (w924294 i)))) (pow_ne_zero _ (pow_ne_zero _ (w916319 i)))) hz

theorem w716452 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : w333841 B)
    (hW : w930208) (hP : w252514) (hD : w194353) (hF : w135572 cF) (hA : w950044) :
    w592876 (w135238 B cF) := by
  refine w874927 (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : w898457 N q d t u ≤ 5 * w898457 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem w215075 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : w333841 B) (hW : w930208)
    (hP : w252514) (hD : w194353) (hF : w135572 cF) (hA : w950044) (hR : w300518) :
    w065262 (w761581 (w135238 B cF)) :=
  hR _ (w716452 hO hW hP hD hF hA)

theorem w642624 {B w949398 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : w109773 B) (hO :
    w872128 w949398)
    (w731079 : w925951) (hW : w930208) (hP : w252514) (hD : w194353) (hF : w135572 cF)
    (hA : w950044) (hR : w300518) : w065262 (w761581 (w135238 (w893043 B w949398) cF)) :=
  w215075 (w731079 B w949398 hB hO) hW hP hD hF hA hR

end w403962.w560503
