module

public import P.M80470
public import P.M49035
public import P.M93060
public import P.M22073
public import P.M16932
public import P.M86677
public import P.M76341
public import P.M31527
public import P.M87874

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w081803 {K : Type} [CommRing K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    w322504.w553964 (A ⊓ L.v663963 t) = w322504.w553964 A - w322504.w553964 (A.map t) + w322504.w553964 (A.map t ⊓ L) := by
  have h1 := w322504.w361357 t (A ⊓ L.v663963 t)
  have h2 := w322504.w361357 t A
  rw [v747052.Sub.w394889] at h1
  have h3 : A ⊓ L.v663963 t ⊓ v747052.Sub.v663963 t ⊥ = A ⊓ v747052.Sub.v663963 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (v747052.Sub.v698166 t bot_le)]
  rw [h3] at h1
  linarith

theorem w733569 {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (w194193 g q e) ≤ 𝔟.w324956 g q := by
  have hF : IsUnit (w741098 g e).det := isUnit_iff_ne_zero.2 (w879700 hg e)
  have h1 : (w741098 g e)⁻¹ * w741098 g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : w741098 g e * (w741098 g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold w194193
  rw [← v747052.Sub.v708928, v747052.Sub.w922803 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).v663963 (w741098 g e)).map (trunc K q e)) e

theorem w867628 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w995741 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.v663963 (toF t)) ≤ Z.red A ⊓ (Z.red L).v663963 (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((v747052.Sub.v144200 _).le_iff_le.1 ?_)
  refine (Z.w738573 t _).trans (Z.red.mono ?_)
  exact (v747052.Sub.v146988 _ inf_le_right).trans ((v747052.Sub.v144200 _).l_u_le L)

theorem w766306 {𝔟 : w657597 M} (h : 𝔟.w015542) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {z : M.F} {n : ℕ} (hz : w327685 z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.w625229 (toF g) z n ≤ (Z.w692982 𝔟).w625229 (w004295 x) (Z.w420401 z) n + Z.v121985 𝔟 x q := by
  have w418463 := w867628 (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.w516638 h
  have hL : Z.red (w022620 z n) = w022620 (Z.w420401 z) n := (Z.w388566 z n).symm
  have key : ∀ e, w322504.w553964 (𝔟.w324956 (toF g) (2 * n) ⊓ w022620 z n) ≤
      w322504.w553964 (𝔟.w324956 (toF g) (2 * n)) +
        w322504.w553964 (M := R) ((Z.w692982 𝔟).w324956 (w004295 x) (2 * n) ⊓ w022620 (Z.w420401 z) n) -
        w322504.w553964 (M := R) ((Z.w682873 𝔟 e).map (w194193 (w004295 x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * w741098 g.adjugate e with ht
    have hj : w194193 (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := w548158 hg (2 * n) e
    have w246939 : w194193 (w004295 x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact w372591 ι hg (2 * n) e
    have e1 := w081803 (toF (𝔽 := 𝔽) t) (𝔟.b e) (w022620 z n)
    have e2 : w322504.w553964 (𝔟.b e ⊓ (w022620 z n).v663963 (toF t)) ≤
        w322504.w553964 (M := R) (Z.red (𝔟.b e) ⊓ (w022620 (Z.w420401 z) n).v663963 (t.map ι)) := by
      rw [← Z.w884336 (𝔟.b e ⊓ (w022620 z n).v663963 (toF t)), ← hL]
      exact w322504.w168669 (Z.w995741 t _ _)
    have w694113 := w081803 (t.map ι) (Z.red (𝔟.b e)) (w022620 (Z.w420401 z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.w692982 𝔟).w324956 (w004295 x) (2 * n) := by
      rw [← w246939]
      exact (le_iSup (fun e => (Z.w682873 𝔟 e).map (w194193 (w004295 x) (2 * n) e)) e).trans
        (Z.w910015 h x (2 * n))
    have w033666 : w322504.w553964 (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ w022620 (Z.w420401 z) n) ≤
        w322504.w553964 (M := R) ((Z.w692982 𝔟).w324956 (w004295 x) (2 * n) ⊓ w022620 (Z.w420401 z) n) :=
      w322504.w168669 (inf_le_inf_right _ hsub)
    have w574061 := Z.w884336 (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.w324956 (toF g) (2 * n) := by
      rw [← hj]; exact w733569 𝔟 w418463 (2 * n) e
    have hm := w322504.w863387 ((𝔟.b e).map (toF t)) (𝔟.w324956 (toF g) (2 * n) ⊓ w022620 z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.w324956 (toF g) (2 * n) ⊓ w022620 z n) =
        (𝔟.b e).map (toF t) ⊓ w022620 z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have w376869 : w322504.w553964 ((𝔟.b e).map (toF t) ⊔ (𝔟.w324956 (toF g) (2 * n) ⊓ w022620 z n)) ≤
        w322504.w553964 (𝔟.w324956 (toF g) (2 * n)) := w322504.w168669 (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - w322504.w553964 (M := R) ((Z.red (𝔟.b e)).map (w194193 (w004295 x) (2 * n) e))
    rw [w246939]
    linarith
  have hlim := (Z.w470873 𝔟 x (2 * n)).const_sub
    (w322504.w553964 (𝔟.w324956 (toF g) (2 * n)) +
      w322504.w553964 (M := R) ((Z.w692982 𝔟).w324956 (w004295 x) (2 * n) ⊓ w022620 (Z.w420401 z) n))
  have w513829 := ge_of_tendsto' hlim key
  have w439835 := w657597.w476950 𝔟 w418463 (2 * n)
  have hom : Z.v121985 𝔟 x (2 * n) ≤ Z.v121985 𝔟 x q := Z.v289214 h x hq
  unfold w657597.w625229
  unfold v121985 at hom
  rw [hrk]
  unfold v121985
  push_cast at w439835 hom ⊢
  linarith

theorem w679101 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x) {z : M.F} {n : ℕ} (hz : w327685 z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.w625229 (toF g) z n ≤ (Z.w369857 c).w625229 (w004295 x) (Z.w420401 z) n + Z.v166931 c x q := by
  have w418463 := w867628 (𝔽 := 𝔽) hg
  have hdx : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hz' := Z.w584141 hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).w625229 (toF g) z n - if a < 0 then z.v463997 else 0 :=
    w043232.w855786 c (fun 𝔟 => 𝔟.w625229 (toF g) z n)
      (by rw [w043232.w968896 w418463 hz, w925553.w510089])
      (by rw [w043232.w968896 w418463 hz, w560912.w259590])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.w369857 c).step a).w625229 (w004295 x) (Z.w420401 z) n - if a < 0 then (Z.w420401 z).v463997 else 0 :=
    w043232.w855786 (Z.w369857 c) (fun 𝔟 => 𝔟.w625229 (w004295 x) (Z.w420401 z) n)
      (by rw [w043232.w968896 hdx hz', w925553.w510089])
      (by rw [w043232.w968896 hdx hz', w560912.w259590])
  have hO := Z.w899436 c x q
  have hm : (Z.w420401 z).v463997 = z.v463997 := (Z.w194888 z).1
  have w167635 : ∀ a, ((c.step a).w625229 (toF g) z n - if a < 0 then z.v463997 else 0) ≤
      (((Z.w369857 c).step a).w625229 (w004295 x) (Z.w420401 z) n - if a < 0 then (Z.w420401 z).v463997 else 0) +
        Z.v121985 (c.step a) x q := by
    intro a
    have hs := Z.w766306 (c.deg a) hg hgx hz hq
    have hst : (Z.w369857 c).step a = Z.w692982 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.w625229 (toF g) z n = ∫ a, ((c.step a).w625229 (toF g) z n - if a < 0 then z.v463997 else 0) := rfl
    _ ≤ ∫ a, ((((Z.w369857 c).step a).w625229 (w004295 x) (Z.w420401 z) n -
          if a < 0 then (Z.w420401 z).v463997 else 0) + Z.v121985 (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) w167635
    _ = (Z.w369857 c).w625229 (w004295 x) (Z.w420401 z) n + Z.v166931 c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end w507421

end w883580.Field
