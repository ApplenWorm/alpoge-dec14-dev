module
public import P.M91876
public import P.M96835
public import P.M75980
import P.M08822
import P.M07794
import P.M44294
import P.M85652
import P.M86677
import P.M16932
import P.M64423
import P.M51352
import P.M80787
import P.M38715
import P.M69789
import P.M72865

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace w883580.Field
open w357961 w903466 w904492 Polynomial

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w335880 {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {R : ℕ} (hz : w327685 z R) :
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

theorem w870590 {𝔟 : w657597 M} (h : 𝔟.w015542) {s u : O} (w905690 : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : w327685 z R) :
    (B.val (s - u) : ℝ) * (𝔟.w625229 (toF (w025540 u)) z R - z.v463997 * 𝔟.v857391 - B.w630965 𝔟 s (2 * R)) ≤
      B.T.w605439 (B.w199037 (𝔟.v892529 (algebraMap O 𝔽 s, 1))) (B.v485645.v885041 ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with w381514
  set w010739 : ℝ≥0 := (w : ℝ≥0) with w516914
  have w615933 : s - u ≠ 0 := sub_ne_zero.2 w905690
  have hw1 : 1 ≤ w := by
    have h := (B.w086193 (s - u) w615933 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.w199037 (𝔟.v892529 (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.w087250 (𝔟.v892529 (algebraMap O 𝔽 s, 1))
  have hrk : T.v857391 I = 𝔟.v857391 := by rw [hpure.2, w657597.w453610 𝔟 hp]
  have w168678 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (w025540 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [w025540, Matrix.det_fin_two]
  set w825026 : M.Sub (Fin n) := 𝔟.w324956 (toF (w025540 u)) n with w683326
  have hN : w825026.map (w904492.w165934 (Polynomial.X : 𝔽[X]) n n) ≤ w825026 := w657597.w871760 𝔟 hg Polynomial.X n
  have w486484 : w322504.w553964 w825026 = n * 𝔟.v857391 := w657597.w476950 𝔟 hg n
  have hfin : (Set.range z.step).Finite := w335880 hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((w010739 : ℝ≥0) : ℝ) = (w : ℝ) := by simp [w516914]
  set N := T.w857491 ((R : ℝ) * (w010739 : ℝ)) (B.v485645.w893878 (w010739 • z)).pt.1 with w902749
  have hnq : ∀ i : ℕ, T.w857491 ((i * w : ℕ) : ℝ) (B.w199037 (U i)) ≤ N := by
    intro i
    have h' := w645948.w038783 B.v485645 hfin w010739 (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (w010739 : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.w857491 ((n * w : ℕ) : ℝ) (T.o.pow Unit) with w850221
  have w212592 : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.w557385] at h'
  have w911673 := B.w062021 w615933 mono top hnq hN
  set w136728 := B.v847465 (w904492.w781849 (s - u, 1) n) (B.w199037 w825026) with w393951
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.v847465 (w904492.w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ⊔ T.w857491 (2 * R) I) + T.rel w136728 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := w904492.w741098 !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have w983196 : toF F' = w904492.w741098 ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      w904492.w902598 (algebraMap O 𝔽) _ e
    have w728137 : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (w025540 u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, Matrix.mul_apply, Fin.sum_univ_two]
    have w266882 : G'.map (w904492.w741098 (toF (w025540 u)) e) = 𝔟.b e := by
      rw [hG', w983196, v747052.Sub.v708928, ← w904492.w582074, w728137, w904492.w593872, v747052.Sub.v117787]
    have w513829 : G'.map (w904492.trunc 𝔽 n e) ≤ w825026 := by
      have w912953 : G' ≤ (𝔟.b e).v663963 (w904492.w741098 (toF (w025540 u)) e) := by
        rw [← v747052.Sub.w122697, w266882]
      exact le_trans (v747052.Sub.v146988 _ w912953) (le_iSup (fun e' =>
        ((𝔟.b e').v663963 (w904492.w741098 (toF (w025540 u)) e')).map (w904492.trunc 𝔽 n e')) e)
    have w000881 : w904492.w781849 (s - u, 1) e * F' = w904492.w781849 (s, 1) e := by
      rw [hF', w904492.w911748]
      congr 1
      simp
    have h2 : B.v847465 (w904492.w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ≤ B.v847465 (w904492.w781849 (s - u, 1) e) (B.w199037 G') := by
      rw [← w000881, ← B.w560156]
      exact (B.w967652 _).monotone_l (B.w536965 F' (𝔟.b e))
    have h3 := B.w137944 w615933 w513829
    set w596240 := B.v847465 (w904492.w781849 (s, 1) e) (B.w199037 (𝔟.b e)) with w356727
    have w389953 : w596240 ∈ T.C Unit := B.w859572 _ _ (B.w087250 (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (w596240 ⊔ T.w857491 ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (w596240 ⊔ T.w857491 ((w : ℕ) * (2 * R : ℝ)) I) N :=
      w924590.w668624 _ _ _ _
    have w712970 : T.w857491 ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ w212592
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [w850221, e1]
      exact (T.w369498 _ hpure.1.1 T.w909028).2 w168678
    have t2 : T.rel (w596240 ⊔ T.w857491 ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel w136728 N := by
      calc _ ≤ T.rel w596240 N + T.rel (T.w857491 ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using w289466.w168318 _ w596240 N _ N
        _ = T.rel w596240 N := by rw [T.w644840 w712970, add_zero]
        _ ≤ T.rel (w136728 ⊔ Y) N := w289466.w473026 _ (h2.trans h3) N
        _ ≤ T.rel w136728 N + T.rel Y N := by simpa using w289466.w168318 _ w136728 N Y N
        _ = T.rel w136728 N := by rw [T.w644840 w212592, add_zero]
    have w823203 := w645948.w001949 (T := T) hpure.1.1 w389953 (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add w823203 t2
      _ = _ := rfl
  have w426728 : 0 ≤ 𝔟.v857391 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have w398848 : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set w250934 := w322504.w553964 (w825026 ⊓ w904492.w264436 fun j : Fin n => U j) with w439999
  have w602613 : T.rel w136728 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add w911673)
  have w978978 : (T.rel w136728 N).toReal ≤ wr * (2 * R * 𝔟.v857391 - w250934) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top w911673
    rw [ENNReal.toReal_add w602613 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [w486484, hn'] at e2
    have h1 := le_max_left (wr * w250934) 0
    have h2 : max (wr * (2 * R * 𝔟.v857391)) 0 = wr * (2 * R * 𝔟.v857391) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have w220495 : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.v857391 - w250934)) / wr ≤
      (T.rel I (B.v847465 (w904492.w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ⊔ T.w857491 (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.v847465 (w904492.w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ⊔ T.w857491 (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (w289466.w895721 _ _ le_sup_right)
      have h' := w645948.w382817 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.w644840 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.v847465 (w904492.w781849 (s, 1) e) (B.w199037 (𝔟.b e)) ⊔ T.w857491 (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, w602613⟩) (key e)
    rw [ENNReal.toReal_add hm w602613, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ w398848, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.v857391 - w250934)) / wr ≤ B.w630965 𝔟 s (2 * R) :=
    le_ciInf w220495
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.v857391 - w250934) + wr * B.w630965 𝔟 s (2 * R) := by
    rw [div_le_iff₀ w398848] at hτ
    linarith [mul_comm (B.w630965 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.v463997) * (w010739 : ℝ) * T.v857391 I - (T.rel I N).toReal ≤
      T.w605439 I (B.v485645.v885041 (w010739 • z)).pt.1 := w645948.w059901 B.v485645 hpure.1 z w010739 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.w625229 (toF (w025540 u)) z R = w250934 - R * 𝔟.v857391 := rfl
  show wr * (𝔟.w625229 (toF (w025540 u)) z R - z.v463997 * 𝔟.v857391 - B.w630965 𝔟 s (2 * R)) ≤
    T.w605439 I (B.v485645.v885041 (w010739 • z)).pt.1
  rw [hcon]
  calc wr * (w250934 - R * 𝔟.v857391 - z.v463997 * 𝔟.v857391 - B.w630965 𝔟 s (2 * R))
      = ((R : ℝ) - z.v463997) * wr * 𝔟.v857391 -
          (wr * (2 * R * 𝔟.v857391 - w250934) + wr * B.w630965 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.v463997) * wr * 𝔟.v857391 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end v640539
end w883580.Field
