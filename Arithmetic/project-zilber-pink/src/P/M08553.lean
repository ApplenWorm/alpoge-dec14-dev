module

public import P.M47837
public import P.M86859
import P.M51352
import P.M76341
import P.M80717
import P.M38715
import P.M07387
import P.M88122
import P.M71103
import P.M17602
import P.M86432

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

def w630965 (𝔟 : w657597 A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.w199037 P (𝔟.v892529 ((s : ℚ), 1)))
    ((A.w199037 P (𝔟.b e)).map (w645948.ev s e) ⊔ (A.pl P).T.w857491 E (A.w199037 P (𝔟.v892529 ((s : ℚ), 1))))).toReal

theorem w921759 (𝔟 : w657597 A.M) (s : ℤ) (E : ℝ) : 0 ≤ w630965 P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem w135436 (𝔟 : w657597 A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : w630965 P 𝔟 s E ≤ E * 𝔟.v857391 := by
  set T := (A.pl P).T
  set I := A.w199037 P (𝔟.v892529 ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.w087250 P (𝔟.v892529 ((s : ℚ), 1))
  have hrk : T.v857391 I = 𝔟.v857391 := by rw [hpure.2, w657597.w453610 𝔟 hp]
  have w054873 : T.rel I (T.w857491 E I) = ENNReal.ofReal (E * 𝔟.v857391) := by
    have h := w645948.w382817 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.w644840 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.w199037 P (𝔟.b e)).map (w645948.ev s e) ⊔ T.w857491 E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.w199037 P (𝔟.b 0)).map (w645948.ev s 0) ⊔ T.w857491 E I) ≤ T.rel I (T.w857491 E I) :=
    w289466.w895721 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.v857391 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.w857491 E I)).toReal := ENNReal.toReal_mono (by rw [w054873]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.v857391 := by rw [w054873, ENNReal.toReal_ofReal hnn]

theorem w647888 (s : ℤ) (E : ℝ) : w630965 P (w657597.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (w921759 P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.w199037 P ((w657597.const (⊤ : A.M.Sub Unit)).v892529 ((s : ℚ), 1)))
        ((A.w199037 P ((w657597.const (⊤ : A.M.Sub Unit)).b e)).map (w645948.ev s e) ⊔
          (A.pl P).T.w857491 E (A.w199037 P ((w657597.const (⊤ : A.M.Sub Unit)).v892529 ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := w645948.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have w098450 : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, w645948.w606511]
  have w592256 : w837720 ℚ t * w837720 ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, w645948.w606511, w837720]
  have w102701 : (⊤ : A.M.Sub Unit) ≤ v746865.w373349 t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = v747052.Sub.map (w837720 ℚ t * w837720 ℚ r) ⊤ := by rw [w592256, v747052.Sub.v117787]
      _ = v747052.Sub.map (w837720 ℚ t) (v747052.Sub.map (w837720 ℚ r) ⊤) := by rw [v747052.Sub.v708928]
      _ ≤ v746865.w373349 t ⊤ := v747052.Sub.v146988 _ le_top
  have hsplit := v746865.w104988 (A := A) (ℓ := P) w098450 (⊤ : A.M.Sub (Fin 1))
  rw [w657597.w166962, w657597.w951173, ← hsplit]
  have hle : A.w199037 P (⊤ : A.M.Sub Unit) ≤ A.w199037 P (v746865.w373349 t ⊤) := (A.w199037 P).monotone w102701
  rw [(A.pl P).T.w644840 (le_sup_of_le_left hle)]
  simp

theorem w008922 (s : ℤ) (E : ℝ) : w630965 P (w657597.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold w630965
  simp only [w657597.w166962, v746865.w422231]
  simp [(A.pl P).T.w644840 bot_le]

theorem w753815 {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {R : ℕ} (hz : w327685 z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem w870590 {𝔟 : w657597 A.M} (h : 𝔟.w015542) {s u : ℤ} (w905690 : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : w327685 z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.w625229 (w320320 u) z R - z.v463997 * 𝔟.v857391 - w630965 P 𝔟 s (2 * R)) ≤
      A.w689796 P (𝔟.v892529 ((s : ℚ), 1)) ((A.pl P).v885041 ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set w010739 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with w516914
  have w615933 : s - u ≠ 0 := sub_ne_zero.2 w905690
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 w615933) hd
  set I := A.w199037 P (𝔟.v892529 ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.w087250 P (𝔟.v892529 ((s : ℚ), 1))
  have hrk : T.v857391 I = 𝔟.v857391 := by rw [hpure.2, w657597.w453610 𝔟 hp]
  have w168678 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (w320320 u).det ≠ 0 := by simp [w320320, Matrix.det_fin_two]
  set w825026 : A.M.Sub (Fin n) := 𝔟.w324956 (w320320 u) n with w683326
  have hN : v746865.w373349 (w645948.shift n) w825026 ≤ w825026 := by
    rw [v746865.w373349, w645948.w325762]
    exact w657597.w871760 𝔟 hg Polynomial.X n
  have w486484 : w322504.w553964 w825026 = n * 𝔟.v857391 := w657597.w476950 𝔟 hg n
  have hfin : (Set.range z.step).Finite := w753815 hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((w010739 : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [w516914]
  have hnq : ∀ i : ℕ, T.w857491 ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.w199037 P (U i)) ≤
      T.w857491 ((R : ℝ) * (w010739 : ℝ)) ((A.pl P).w893878 (w010739 • z)).pt.1 := by
    intro i
    have h' := w645948.w038783 (A.pl P) hfin w010739 (R : ℝ) (i : ℝ)
    rw [A.w922226, ← hqr]
    exact h'
  set N := T.w857491 ((R : ℝ) * (w010739 : ℝ)) ((A.pl P).w893878 (w010739 • z)).pt.1 with w902749
  set Y := T.w857491 ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with w850221
  have w212592 : Y ≤ N := by
    have h' := hnq n
    rwa [top, v746865.w557385] at h'
  have w911673 := w645948.w062021 P w615933 mono top hnq hN
  set w136728 := v747052.Sub.map (w645948.ev (s - u) n) (A.w199037 P w825026) with w393951
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.w199037 P (𝔟.b e)).map (w645948.ev s e) ⊔ T.w857491 (2 * R) I) + T.rel w136728 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := w904492.w741098 !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := v746865.w373349 F' (𝔟.b e) with hG'
    have w983196 : w837720 ℚ F' = w904492.w741098 !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← w904492.w902598]
      rfl
    have w728137 : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * w320320 u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [w320320]
    have w266882 : v747052.Sub.map (w904492.w741098 (w320320 u) e) G' = 𝔟.b e := by
      rw [hG', v746865.w373349, w983196, v747052.Sub.v708928, ← w904492.w582074, w728137, w904492.w593872, v747052.Sub.v117787]
    have w513829 : v746865.w373349 (w904492.trunc ℤ n e) G' ≤ w825026 := by
      have w912953 : G' ≤ v747052.Sub.v663963 (w904492.w741098 (w320320 u) e) (𝔟.b e) := by
        rw [← v747052.Sub.w122697, w266882]
      rw [v746865.w373349, w645948.w791793]
      exact le_trans (v747052.Sub.v146988 _ w912953) (le_iSup (fun e' =>
        v747052.Sub.map (w904492.trunc ℚ n e') (v747052.Sub.v663963 (w904492.w741098 (w320320 u) e') (𝔟.b e'))) e)
    have w000881 : w645948.ev (s - u) e * F' = w645948.ev s e := by
      rw [hF']
      erw [w904492.w911748]
      congr 1
      simp
    have h2 : v747052.Sub.map (w645948.ev s e) (A.w199037 P (𝔟.b e)) ≤ v747052.Sub.map (w645948.ev (s - u) e) (A.w199037 P G') := by
      rw [← w000881, ← v747052.Sub.v708928]
      exact v747052.Sub.v146988 _ (A.w536965 P F' (𝔟.b e))
    have h3 := w645948.w137944 P w615933 w513829
    set w596240 := v747052.Sub.map (w645948.ev s e) (A.w199037 P (𝔟.b e)) with w356727
    have w389953 : w596240 ∈ T.C Unit := T.w944867 _ _ (A.w087250 P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (w596240 ⊔ T.w857491 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (w596240 ⊔ T.w857491 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      w924590.w668624 _ _ _ _
    have w712970 : T.w857491 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ w212592
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [w850221, e1]
      exact (T.w369498 _ hpure.1.1 T.w909028).2 w168678
    have t2 : T.rel (w596240 ⊔ T.w857491 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel w136728 N := by
      calc _ ≤ T.rel w596240 N + T.rel (T.w857491 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using w289466.w168318 _ w596240 N _ N
        _ = T.rel w596240 N := by rw [T.w644840 w712970, add_zero]
        _ ≤ T.rel (w136728 ⊔ Y) N := w289466.w473026 _ (h2.trans h3) N
        _ ≤ T.rel w136728 N + T.rel Y N := by simpa using w289466.w168318 _ w136728 N Y N
        _ = T.rel w136728 N := by rw [T.w644840 w212592, add_zero]
    have w823203 := w645948.w001949 (T := T) hpure.1.1 w389953 (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add w823203 t2
      _ = _ := rfl
  have w426728 : 0 ≤ 𝔟.v857391 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have w398848 : 0 < w := by rw [hw]; exact_mod_cast hw1
  set w250934 := w322504.w553964 (w825026 ⊓ w904492.w264436 fun j : Fin n => U j) with w439999
  have w602613 : T.rel w136728 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add w911673)
  have w978978 : (T.rel w136728 N).toReal ≤ w * (2 * R * 𝔟.v857391 - w250934) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top w911673
    rw [ENNReal.toReal_add w602613 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [w486484, hn'] at e2
    have h1 := le_max_left (w * w250934) 0
    have h2 : max (w * (2 * R * 𝔟.v857391)) 0 = w * (2 * R * 𝔟.v857391) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have w220495 : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.v857391 - w250934)) / w ≤
      (T.rel I ((A.w199037 P (𝔟.b e)).map (w645948.ev s e) ⊔ T.w857491 (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.w199037 P (𝔟.b e)).map (w645948.ev s e) ⊔ T.w857491 (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (w289466.w895721 _ _ le_sup_right)
      have h' := w645948.w382817 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.w644840 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.w199037 P (𝔟.b e)).map (w645948.ev s e) ⊔ T.w857491 (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, w602613⟩) (key e)
    rw [ENNReal.toReal_add hm w602613, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ w398848, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.v857391 - w250934)) / w ≤ w630965 P 𝔟 s (2 * R) :=
    le_ciInf w220495
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.v857391 - w250934) + w * w630965 P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ w398848] at hτ
    linarith [mul_comm (w630965 P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.v463997) * (w010739 : ℝ) * T.v857391 I - (T.rel I N).toReal ≤
      T.w605439 I ((A.pl P).v885041 (w010739 • z)).pt.1 := w645948.w059901 (A.pl P) hpure.1 z w010739 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.w625229 (w320320 u) z R = w250934 - R * 𝔟.v857391 := rfl
  show w * (𝔟.w625229 (w320320 u) z R - z.v463997 * 𝔟.v857391 - w630965 P 𝔟 s (2 * R)) ≤
    T.w605439 I ((A.pl P).v885041 (w010739 • z)).pt.1
  rw [hcon]
  calc w * (w250934 - R * 𝔟.v857391 - z.v463997 * 𝔟.v857391 - w630965 P 𝔟 s (2 * R))
      = ((R : ℝ) - z.v463997) * w * 𝔟.v857391 -
          (w * (2 * R * 𝔟.v857391 - w250934) + w * w630965 P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.v463997) * w * 𝔟.v857391 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem w517528 (c : w569116 A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => w630965 P (c.step a) s E := by
  have h := w904492.w043232.w855786 c (fun 𝔟 => w630965 P 𝔟 s E) (w008922 P s E)
    (w647888 P s E)
  simpa using h

theorem w360276 (c : w569116 A.M) {s u : ℤ} (w905690 : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : w327685 z R) :
    c.w625229 (w320320 u) z R - z.v463997 * (c.v892529 ((s : ℚ), 1)).v463997 - ∫ a, w630965 P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.v892529 ((s : ℚ), 1)) ((A.pl P).v885041 z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with w218842
  have hp : p ≠ 0 := by simp [w218842, Prod.ext_iff]
  have w615933 : s - u ≠ 0 := sub_ne_zero.2 w905690
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 w615933) hd
  set w010739 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with w516914
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have w398848 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((w010739 : ℝ≥0) : ℝ) = w := by simp [w516914, hw]
  have hm : v296260 (A.M.Sub Unit) = 1 := w357961.w080701.w280452 A
  set y := c.v892529 p with hy
  have w424931 : ∀ a, y.step a = (c.step a).v892529 p := fun a => w023178.w120855 _ a
  have w152392 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : w657597 A.M => 𝔟.v892529 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (w424931 a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).v885041 (w010739 • z) with w143865
  have w951778 : (A.pl P).w907786 n0 = 0 := ((A.pl P).w453492 (w010739 • z) 0).2.1
  have hg : (w320320 u).det ≠ 0 := by simp [w320320, Matrix.det_fin_two]
  set f : w657597 A.M → ℝ := fun 𝔟 =>
    𝔟.w625229 (w320320 u) z R - z.v463997 * 𝔟.v857391 - w630965 P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).w625229 (w320320 u) z R - if a < 0 then z.v463997 else 0 :=
    w904492.w043232.w855786 c (fun 𝔟 => 𝔟.w625229 (w320320 u) z R)
      (by simp only [w904492.w043232.w968896 hg hz, w560912.w390320, w468558])
      (by simp only [w904492.w043232.w968896 hg hz, w560912.w259590])
  have hI2 := w560912.w038903 y
  have w568827 := w517528 P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).w625229 (w320320 u) z R - if a < 0 then z.v463997 else 0) -
        z.v463997 * (w919496.val (y.step a) - if a < 0 then v296260 (A.M.Sub Unit) else 0) -
          w630965 P (c.step a) s (2 * R) := by
    funext a
    rw [w424931 a, w322504.w230914, w657597.w453610 _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have w513829 : MeasureTheory.Integrable fun a =>
      ((c.step a).w625229 (w320320 u) z R - if a < 0 then z.v463997 else 0) -
        z.v463997 * (w919496.val (y.step a) - if a < 0 then v296260 (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have w386013 : ∫ a, f (c.step a) =
      c.w625229 (w320320 u) z R - z.v463997 * y.v463997 - ∫ a, w630965 P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub w513829 w568827,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← w560912.w740753]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact w513829.sub w568827
  have hgint : MeasureTheory.Integrable fun a => A.w689796 P ((c.step a).v892529 p) n0 := by
    have h' := w904492.w043232.w855786 c (fun 𝔟 => A.w689796 P (𝔟.v892529 p) n0)
      (by simp only [w657597.w166962]; exact v746865.w740316 P n0)
      (by simp only [w657597.w166962]; exact v746865.w349116 P w951778)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have w167635 : ∀ a, w * f (c.step a) ≤ A.w689796 P ((c.step a).v892529 p) n0 :=
    fun a => w870590 P (c.deg a) w905690 hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.w689796 P ((c.step a).v892529 p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint w167635
  rw [MeasureTheory.integral_const_mul, w386013] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.w689796 P ((c.step a).v892529 p) n0 := by
    rw [v746865.w378804 P w152392 w951778]
    simp_rw [w424931]
  rw [← hby] at hmono
  have w446419 : ∀ n, (A.pl P).b y n = (A.pl P).b y.w219048 n := fun n => by
    have h' := (A.pl P).w110835 1 (-y.v463997) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have w247376 : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).v885041 (t • x) = (A.pl P).v885041 (t • x.w219048) := by
    intro x t
    show (A.pl P).w893878 (t • x).w219048 = (A.pl P).w893878 (t • x.w219048).w219048
    rw [w560912.w500733, w560912.w500733, w560912.w549154 hm]
  have hy0 : y.w219048.v463997 = 0 := w560912.w432460 hm y
  have hx0 : (w010739 • z.w219048).v463997 = 0 := by rw [w560912.w064075, w560912.w432460 hm, mul_zero]
  have w094685 : (1 : ℝ≥0) ≤ w010739 := by rw [w516914]; exact_mod_cast hw1
  have w781514 : w010739⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w094685
  have w890153 := w264880 (A.pl P) hy0 hx0 w781514
  have w190203 : w010739 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos w094685)
  have w985840 : w010739⁻¹ • w010739 • z.w219048 = z.w219048 := by rw [smul_smul, inv_mul_cancel₀ w190203, one_smul]
  rw [w985840] at w890153
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.w219048 ((A.pl P).v885041 (w010739 • z.w219048)) := by
    rw [w446419, w143865, w247376]
  have e2 : (A.pl P).b y ((A.pl P).v885041 z) = (A.pl P).b y.w219048 ((A.pl P).v885041 z.w219048) := by
    rw [w446419]
    have h' := w247376 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have w239754 : ((w010739⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [w239754, ← e1] at w890153
  calc _ = 1 / w * (w * (c.w625229 (w320320 u) z R - z.v463997 * y.v463997 -
          ∫ a, w630965 P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := w890153

end w883580
