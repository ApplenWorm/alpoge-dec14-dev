module
public import P.M33057
public import P.M67832
public import P.M75980
public import P.M67128
public import P.M35124
import P.M22073
import P.M12300
import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w546321 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem w387493 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) (f : 𝓞 L →+* K)
    {w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (w858857 v).map f) (v : Fin k) (x : K × K) :
    D.v957874 v x = w546321 f (w858857 v) x := by
  simp [w904492.v999155.v957874, w546321, hg]

def w952030 (w : w178017 L) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) (hfin : ∀ v, w.w152852 (y v)) (Hn : ℕ) (w691000 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) : w.w555175 k :=
  { w348812 w w858857 w557112 hap y R hy with
    w858857 := w858857
    cast := fun _ => rfl
    one := w557112
    fin := hfin
    H := Hn
    one_le := w691000
    bound := hH }

theorem w101984 (w : w178017 L) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) : ((w348812 w w858857 w557112 hap y R hy).w492462 : ℝ) = k * R := by
  simp [w904492.v999155.w492462, w348812]

theorem w841111 (w : w178017 L) {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, w904492.w327685 (z (nd v)) R) {s : OnePoint L} (hs : (w904492.v749107 s).1 * (p.2 : L) = (w904492.v749107 s).2 * (p.1 : L)) :
    w029595 nd z R s = (w348812 w w858857 w557112 hap (fun v => z (nd v)) R hz).v892529 ((p.1 : L), (p.2 : L)) := by
  classical
  unfold w029595
  exact w104685 w w557112 hap hp hoff hnd (fun u => by simp) z hz hs

theorem w372811 (w : w178017 L) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ} (w691000 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.w152852 (z (nd v))) (hz : ∀ v, w904492.w327685 (z (nd v)) R)
    (s : OnePoint L) (hs : (w904492.v749107 s).1 * (p.2 : L) = (w904492.v749107 s).2 * (p.1 : L)) :
    w.w152852 (w029595 nd z R s) ∧ w032032 (w029595 nd z R s) (k * R) ∧
      (w029595 nd z R s).v463997 = ∑ v, (z (nd v)).v463997 ∧
      ∃ w336717 : v921748 L → ℝ, (∀ q, 0 ≤ w336717 q) ∧
        (∀ T : Finset (v921748 L), ∑ q ∈ T, w336717 q * w.w866283 q ≤
          2 * k * R * (∑ v, w.v319926 (z (nd v)) + w.w809109 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : v921748 L,
          (Pairwise fun v v' => q.1.ι (w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2) ≠ 0) →
          ∀ w258507 : Fin k → OnePoint (w637941 q.1.P), (∀ v, w546321 q.1.ι (w858857 v) (w904492.v749107 (w258507 v)) = 0) →
          ∀ z' : OnePoint (w637941 q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (w258507 v) = w.w420401 q (z (nd v))) →
          ∀ s' : OnePoint (w637941 q.1.P), (w904492.v749107 s').1 * q.1.ι p.2 = (w904492.v749107 s').2 * q.1.ι p.1 →
            dist (w.w420401 q (w029595 nd z R s)) (w029595 w258507 z' R s') ^ 2 ≤ 4 * k * R * w336717 q := by
  classical
  set D := w348812 w w858857 w557112 hap (fun v => z (nd v)) R hz with hD
  set E := w952030 w w858857 w557112 hap (fun v => z (nd v)) R hz hfin Hn w691000 hH with hE
  have hF := w841111 w w557112 hap hp hoff hnd z hz hs
  have e1 : (E.w492462 : ℝ) = k * R := w101984 w w858857 w557112 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have w694113 : (∑ v, w.v319926 (E.z v)) = ∑ v, w.v319926 (z (nd v)) := rfl
  have w317017 : D.w932892 ((p.1 : L), (p.2 : L)) := w192740 w w557112 hap hp hoff _ R hz
  have w248997 : w029595 nd z R s = D.v565840.v892529 (w904492.v749107 s) := by
    unfold w029595
    exact w009761 D _ z R nd (fun u => by simp)
      (fun v => by rw [w387493 D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.w152852 (D.v565840.v892529 ((p.1 : L), (p.2 : L))) := (w.w949725.node E p Hn hp0 w691000 hp₁ hp₂).1
    rwa [w904492.v999155.w775319 D w317017] at hN
  · rw [w248997, ← e1]
    exact w165265 (w904492.v999155.w093978 D (w552798 s))
  · rw [w248997]
    exact w904492.v999155.w818702 D (w552798 s)
  · obtain ⟨w336717, h0, hS, w418967⟩ := w.w949725.goodReduction E
    refine ⟨w336717, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, w694113]
      ring_nf
    · intro q w878094 w304729 w258507 w005494 z' hz' s' hs'
      let E' : w904492.v999155 (w.A.res q.1.P).M k :=
        { g := fun v => (w858857 v).map q.1.ι
          det := fun v => by
            rw [w302447 _ _ (w557112 v)]
            exact one_ne_zero
          w560302 := fun v v' hvv' => w378517 _ (w878094 hvv')
          z := fun v => w.w420401 q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).w584141 (hz v) }
      have w745764 : E.w540751 q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have w325487 : E'.w932892 (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [w387493 E' q.1.ι (fun _ => rfl)]
        have h1 := w304729 v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (w418967 q E' w745764).2 p w325487
      have hF' : w029595 w258507 z' R s' = E'.v892529 (q.1.ι p.1, q.1.ι p.2) := by
        unfold w029595
        rw [w009761 E' _ z' R w258507 (fun u => by simp)
          (fun v => by rw [w387493 E' q.1.ι (fun _ => rfl)]; exact w005494 v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact w419384 E' (w552798 s') w325487 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.w492462 : ℝ) * w336717 q := hb
        _ = 4 * k * R * w336717 q := by rw [e1]; ring

theorem w987424 (w : w178017 L) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ} (w691000 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * (p.1 : 𝓞 L) + w858857 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.w152852 (z (nd v))) (hz : ∀ v, w904492.w327685 (z (nd v)) R)
    (s : OnePoint L) (hs : (w904492.v749107 s).1 * (p.2 : L) = (w904492.v749107 s).2 * (p.1 : L)) :
    w.v319926 (w029595 nd z R s) ≤ ∑ v, w.v319926 (z (nd v)) +
      w.w809109 * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have w009678 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := w952030 w w858857 w557112 hap (fun v => z (nd v)) R hz hfin Hn w691000 hH with hE
  have hF : w029595 nd z R s = E.v892529 ((p.1 : L), (p.2 : L)) := by
    rw [w841111 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w w557112 hap hp.intCast hoff hnd z hz
      (by simpa [hc1, w009678] using hs)]
    simp only [hc1, w009678]
    rfl
  have w317017 : E.w932892 ((p.1 : L), (p.2 : L)) := by
    have h := w192740 (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w w557112 hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, w009678] at h
    exact h
  have e1 : (E.w492462 : ℝ) = k * R := w101984 w w858857 w557112 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have w694113 : (∑ v, w.v319926 (E.z v)) = ∑ v, w.v319926 (z (nd v)) := rfl
  rw [hF]
  refine (((w.w949725.w598983 E).2 p hp w317017).2).trans (le_of_eq ?_)
  rw [e1, e2, w694113]

theorem w757662 (w : w178017 L) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ} (w691000 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, w858857 v 0 0 * u + w858857 v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.w152852 (z (nd v))) (hz : ∀ v, w904492.w327685 (z (nd v)) R)
    (s : OnePoint L) (hs : (w904492.v749107 s).1 = (w904492.v749107 s).2 * (u : L)) :
    w.v319926 (w029595 nd z R s) ≤ ∑ v, w.v319926 (z (nd v)) +
      w.w809109 * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have w084441 : ∀ v, w858857 v 0 0 * u + w858857 v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := w952030 w w858857 w557112 hap (fun v => z (nd v)) R hz hfin Hn w691000 hH with hE
  have hF : w029595 nd z R s = E.v892529 ((u : L), 1) := by
    rw [w841111 (p := (u, 1)) w w557112 hap isCoprime_one_right w084441 hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have w317017 : E.w932892 ((u : L), 1) := by
    have h := w192740 (p := (u, 1)) w w557112 hap isCoprime_one_right w084441 (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.w492462 : ℝ) = k * R := w101984 w w858857 w557112 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have w694113 : (∑ v, w.v319926 (E.z v)) = ∑ v, w.v319926 (z (nd v)) := rfl
  rw [hF]
  refine (((w.w949725.w598983 E).1 u w317017).2).trans (le_of_eq ?_)
  rw [e1, e2, w694113]

end w883580.Field.v690086
