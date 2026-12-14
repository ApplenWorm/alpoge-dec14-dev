module
public import P.M25131
public import P.M90104
public import P.M66684
public import P.M96062
public import P.M70494
public import P.M87874

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w153484

theorem w495060 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (w982506.v388986 t).map f = w982506.v388986 (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [w982506.v388986]
  · by_cases hij : i = j <;> simp [w982506.v388986, Matrix.one_apply, hij]

theorem w826736 {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    w322504.w553964 (Λ.v663963 t) = w322504.w553964 ((⊤ : M.Sub ι).w530411 Λ) -
      w322504.w553964 (((⊤ : M.Sub ι).w530411 Λ).map (w982506.v388986 t)) := by
  have h1 := w322504.w361357 (w982506.v388986 t) ((⊤ : M.Sub ι).w530411 Λ)
  have h2 := w982506.w923097 t Λ
  unfold w982506.v076777 at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w152924 (p : v921748 L) {k : ℕ} (E : h.w555175 k) (E' : w904492.v999155 (h.A.res p.1.P).M k) (hE : E.w540751 p E')
    (e : ℕ) (hfin : (h.w683382 p).v918804 (w982506.v388986 (w793363 E.w858857 E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R)) ≠ ∞) :
    w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) ≤
      ((h.w683382 p).v918804 (w982506.v388986 (w793363 E.w858857 E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.w915440 e = (w982506.lam E.z E.R).v663963 ((w793363 E.w858857 E.R e).map (algebraMap (𝓞 L) L)) :=
    w797651 (algebraMap (𝓞 L) L) E.tov999155 E.w858857 E.cast E.one e
  have h2 : E'.w915440 e = (w982506.lam E'.z E'.R).v663963 ((w793363 E.w858857 E'.R e).map p.1.ι) :=
    w797651 p.1.ι E' E.w858857 hg E.one e
  have hΛ : w982506.lam E'.z E.R = (h.res p).red (w982506.lam E.z E.R) := by
    unfold w982506.lam
    rw [w507421.w445812]
    congr 1
    funext i
    rw [hz]
    simp only [v166225.w420401, w507421.w420401, w560912.w040377]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := w793363 E.w858857 E.R e
  set Λ := w982506.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).w530411 Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).w530411 ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).w099784, w507421.w362072]
  have w428092 : ((h.res p).red S).map ((w982506.v388986 t).map p.1.ι) ≤
      (h.res p).red (S.map ((w982506.v388986 t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).w738573 _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((w982506.v388986 t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((w982506.v388986 t).map p.1.ι)) ≤ (h.w683382 p).v918804 (w982506.v388986 t) S :=
    (h.res p).w817150 _ S
  have a1 := w826736 (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := w826736 (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← w495060] at a1
  rw [← w495060] at a2
  have a3 := (h.res p).w884336 S
  have w560602 := (h.res p).w884336 (S.map ((w982506.v388986 t).map (algebraMap (𝓞 L) L)))
  have w531508 := w322504.w462199 w428092
  have w142267 := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem w520933 (P : Nat.Primes) {k : ℕ} (E : h.w555175 k) (w364312 : h.W.v968609 (w982506.lam E.z E.R))
    (s : Finset (v921748 L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : v921748 L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : w904492.v999155 (h.A.res p.1.P).M k, E.w540751 p E' ∧
      g p = w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) :
    ∑ p ∈ s, g p ≤
      h.A.w884184 P (w982506.v388986 (v675756 h.ω (w793363 E.w858857 E.R e)))
        (v747052.Sub.w530411 ⊤ (h.e (w982506.w775258 E.R) (w982506.lam E.z E.R))) := by
  set t := w793363 E.w858857 E.R e
  set Λ := w982506.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).w530411 Λ
  have hW : h.A.v968609 (v747052.Sub.w530411 (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (w982506.w775258 E.R) Λ)) :=
    v746865.w999643 v746865.w515103 (h.w918207 _ w364312)
  have hfin : h.A.w546686 P (w982506.v388986 (v675756 h.ω t))
      (v747052.Sub.w530411 ⊤ (h.e (w982506.w775258 E.R) Λ)) ≠ ∞ :=
    v746865.w892656 P (h.deg.summable _ _ hW)
  have hA : h.A.w546686 P (v675756 h.ω (w982506.v388986 t)) (h.e _ S) =
      h.A.w546686 P (w982506.v388986 (v675756 h.ω t)) (v747052.Sub.w530411 ⊤ (h.e (w982506.w775258 E.R) Λ)) := by
    rw [w320649.w220088 h.toExt Λ, w320649.w208731]
    exact v746865.w018713 P (Equiv.sumProdDistrib (Fin e) (w982506.w775258 E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.w981906 P s hs (w982506.v388986 t) S
  rw [hA] at hsum
  have w713276 : ∀ p ∈ s, (h.w683382 p).v918804 (w982506.v388986 t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [v746865.w868590]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.w683382 p).v918804 (w982506.v388986 t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', w745764, hgp⟩ := hg p hp
        rw [hgp]
        exact w152924 h p E E' w745764 e (w713276 p hp)
    _ = (∑ p ∈ s, (h.w683382 p).v918804 (w982506.v388986 t) S).toReal := (ENNReal.toReal_sum w713276).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end w153484

end w883580.Field
