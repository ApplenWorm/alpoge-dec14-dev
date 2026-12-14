module
public import P.M89237
public import P.M77016
import P.M78089
import P.M68071

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w437213)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803
open _root_.w357961 _root_.w357961.w075803
open w903466

theorem w942439 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (hM : M.v296260 = 1) {k : ℕ} (D : w904492.v999155 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = w904492.w004295 (N v)) {s : K × K} (hs : s ≠ 0) :
    v754111 hM N D.z s = (D.h hM).v892529 s :=
  w372711 hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def w211627 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem w257241 (K : Type) [Field K] (v : Fin 3) : w904492.w004295 (w447294 K v) = w837720 K (w211627 v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [w211627, w447294, w904492.w004295, w837720]
theorem w869711 (v : Fin 3) : (w211627 v).det = 1 := by
  fin_cases v <;> simp [w211627, Matrix.det_fin_two]
theorem w526974 (v : Fin 3) : v232916 (w211627 v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [w211627]
theorem w910310 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : v746865} {Γ : Type} {Z : w131897 → Γ} {I : Finset v642603} {l : ℝ≥0} {ρ : ℕ}
theorem w791305 (P : Nat.Primes) (h : Loc Z) : A.w420401 P (w501155 A.tow058570 l Z) = w501155 (A.res P) l Z := by
  rw [w501155, w501155, A.w817772, A.w089514 P (w080701.w437213 h)]
theorem w608123 (P : Nat.Primes) (y : A.M.F) : A.w420401 P (v708981 ρ y) = v708981 ρ (A.w420401 P y) := by
  rw [v708981, v708981, A.w757567, A.w526263]

private theorem w356831 {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).v189190 1 0 one_pos = c • y.v189190 (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine w560912.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [w560912.w722726, w560912.w927538 hc, w560912.w927538 hc, w560912.w722726]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem w561841 {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).v311397 (c * B) = c • y.v311397 B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine w560912.ext (funext fun a => ?_)
  rw [w560912.w664324, w560912.w927538 hc, w560912.w927538 hc, w560912.w664324, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem w662245 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set v642603)) :
    A.w152852 (v708981 ρ (w501155 A.tow058570 l Z)) ∧
    d.D (v708981 ρ (w501155 A.tow058570 l Z)) ≤ C * (w903466.w225675 (w501155 A.tow058570 l Z) + 1) ∧
    ∀ a, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit ((v708981 ρ (w501155 A.tow058570 l Z)).step a) := by
  have on : (w142571.F (Setoid.ker Z)).w892331 I := w142571.w861120 (w080701.w736670.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.w780036 _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : v708981 ρ (w501155 A.tow058570 l Z) =
      l • ((A.F (w142571.F (Setoid.ker Z))).v189190 (1 / l) 0 hl').v311397 (ρ / l) := by
    rw [v708981, w501155, w356831 hl, ← w561841 hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.w179796 l 0 (((A.F (w142571.F (Setoid.ker Z))).v189190 (1 / l) 0 hl').v311397 (ρ / l))
    rw [w560912.w352774] at sc
    rw [sc, w501155, w903466.w889675]
    have w308160 : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (w903466.w225675 (A.F (w142571.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD w308160.le
      _ = C * (l * w903466.w225675 (A.F (w142571.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [w560912.w927538 hl, w560912.w664324]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem w496570 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) (h : Loc Z) : A.w152852 (v708981 ρ (w501155 A.tow058570 l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [w501155, w903466.zero_smul']
    exact (v746865.w152852.v665726.v189190 0 one_pos).v311397 ρ
  · obtain ⟨I, hI⟩ := h
    exact (w662245 hA hl hI).1

theorem w782167 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.w152852 (y v))
    (hρ : ∀ v, w904492.w327685 (y v) ρ) (P : Nat.Primes) : w903466.w225675 (v754111 A.mass (w447294 ℚ) y (0, 1)) ≤
      w903466.w225675 (v568159 (K := AlgebraicClosure (ZMod P)) P (w447294 _) (fun v => A.w420401 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := w662444 w692289 hρ
  let E : v746865.w494126 A 3 :=
    { D with w858857 := w211627, cast v := (hg v).trans (w257241 ℚ v), one := w869711, fin v := hz ▸ hf v, H := 1,
             bound := w526974 }
  obtain ⟨D', hg', hz', hR'⟩ := w662444 (K := AlgebraicClosure (ZMod P)) w692289
    fun v => A.w267651 P (hρ v)
  have red : E.w540751 P D' :=
    ⟨fun v => (hg' v).trans (w257241 _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨w336717, w647923, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (w904492.v749107 ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (w910310 ℚ) (w904492.w420380 _)
  rw [w458405 (A.res P).mass P w692289 (fun v => ⟨ρ, A.w267651 P (hρ v)⟩), ← hz',
    w942439 _ D' hg' (w904492.w420380 _), ← hz, w942439 _ D hg (w910310 ℚ)]
  exact (pow_le_pow_iff_left₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1
    (by rw [e]; linarith [w647923 P])

end w357961.w534253.w357961.w075803
