module
public import P.M04735
public import P.M67832
public import P.M75980
public import P.M13752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

def w377981 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def w029595 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  w674138 (Finset.univ.image nd) z R s

theorem w387493 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k)
    {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = w837720 K (w858857 v)) (v : Fin k) (x : K × K) :
    D.v957874 v x = w377981 (w858857 v) x := by
  simp [w904492.v999155.v957874, w377981, hg, w052776]

def w952030 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) (hfin : ∀ v, A.w152852 (y v)) (Hn : ℕ) (hH : ∀ v, v232916 (w858857 v) ≤ Hn) :
    v746865.w494126 A k :=
  { w348812 w858857 w557112 hap y R hy with w858857 := w858857, cast := fun _ => rfl, one := w557112, fin := hfin, H := Hn, bound := hH }

theorem w101984 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) : ((w348812 w858857 w557112 hap y R hy).w492462 : ℝ) = k * R := by
  simp [w904492.v999155.w492462, w348812]

theorem w841111 {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, w904492.w327685 (z (nd v)) R) {s : OnePoint ℚ} (hs : (w904492.v749107 s).1 * p.2 = (w904492.v749107 s).2 * p.1) :
    w029595 nd z R s = (w348812 w858857 w557112 hap (fun v => z (nd v)) R hz).v892529 (v385319 p) := by
  classical
  unfold w029595
  exact w104685 w557112 hap hp hoff hnd (fun u => by simp) z hz hs

theorem w372811 (hA : d.w339979 2000) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, v232916 (w858857 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.w152852 (z (nd v))) (hz : ∀ v, w904492.w327685 (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (w904492.v749107 s).1 * p.2 = (w904492.v749107 s).2 * p.1) :
    A.w152852 (w029595 nd z R s) ∧ w032032 (w029595 nd z R s) (k * R) ∧
      (w029595 nd z R s).v463997 = ∑ v, (z (nd v)).v463997 ∧
      ∃ w336717 : Nat.Primes → ℝ, (∀ P, 0 ≤ w336717 P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, w336717 P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2) →
          ∀ w258507 : Fin k → OnePoint (w637941 P), (∀ v, w377981 (w858857 v) (w904492.v749107 (w258507 v)) = 0) →
          ∀ z' : OnePoint (w637941 P) → (A.res P).M.F, (∀ v, z' (w258507 v) = A.w420401 P (z (nd v))) →
          ∀ s' : OnePoint (w637941 P), (w904492.v749107 s').1 * (p.2 : w637941 P) = (w904492.v749107 s').2 * (p.1 : w637941 P) →
            dist (A.w420401 P (w029595 nd z R s)) (w029595 w258507 z' R s') ^ 2 ≤ 4 * k * R * w336717 P := by
  classical
  set D := w348812 w858857 w557112 hap (fun v => z (nd v)) R hz with hD
  set E := w952030 w858857 w557112 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := w841111 w557112 hap hp hoff hnd z hz hs
  have e1 : (E.w492462 : ℝ) = k * R := w101984 w858857 w557112 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have w694113 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have w248997 : w029595 nd z R s = D.v565840.v892529 (w904492.v749107 s) := by
    unfold w029595
    exact w009761 D _ z R nd (fun u => by simp) (fun v => by rw [w387493 D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact v746865.w893040 D hfin (v385319 p)
  · rw [w248997, ← e1]
    exact w165265 (w904492.v999155.w093978 D (w552798 s))
  · rw [w248997]
    exact w904492.v999155.w818702 D (w552798 s)
  · obtain ⟨w336717, h0, hS, w418967⟩ := hA.goodReduction E
    refine ⟨w336717, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, w694113]
      ring_nf
    · intro P hP w368970 w258507 w005494 z' hz' s' hs'
      obtain ⟨E', w745764⟩ := v746865.w494126.w492455 E P hP
      have hg' : ∀ v, E'.g v = w837720 (w637941 P) (w858857 v) := w745764.1
      have hp' : ((p.1 : w637941 P), (p.2 : w637941 P)) ≠ 0 := w889114 (P : ℕ) P.2.ne_one hp
      have w325487 : E'.w932892 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [w387493 E' hg']
        show (w858857 v 0 0 : w637941 P) * (p.1 : w637941 P) + (w858857 v 0 1 : w637941 P) * (p.2 : w637941 P) ≠ 0
        have h1 : ((w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 : ℤ) : w637941 P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (w637941 P) (P : ℕ)]
          exact w368970 v
        push_cast at h1
        exact h1
      have hb := (w418967 P E' w745764).2 p w325487
      have hF' : w029595 w258507 z' R s' = E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
        unfold w029595
        rw [w009761 E' _ z' R w258507 (fun u => by simp) (fun v => by rw [w387493 E' hg']; exact w005494 v)
          (fun v => by rw [w745764.2.1 v, hz' v]; rfl) (fun v => by rw [w745764.2.2]; exact le_rfl) s']
        exact w419384 E' (w552798 s') w325487 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.w492462 : ℝ) * w336717 P := hb
        _ = 4 * k * R * w336717 P := by rw [e1]; ring

theorem w987424 (hA : d.w339979 2000) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, v232916 (w858857 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.w152852 (z (nd v))) (hz : ∀ v, w904492.w327685 (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (w904492.v749107 s).1 * p.2 = (w904492.v749107 s).2 * p.1) :
    d.D (w029595 nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := w952030 w858857 w557112 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := w841111 w557112 hap hp hoff hnd z hz hs
  have e1 : (E.w492462 : ℝ) = k * R := w101984 w858857 w557112 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have w694113 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.w688688 E p hp (w192740 w557112 hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, w694113]
  ring_nf

end w883580
