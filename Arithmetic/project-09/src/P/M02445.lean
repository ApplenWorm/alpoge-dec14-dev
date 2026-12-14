module

public import P.M84051
public import P.M77016
import P.M78089
import P.M68071

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

theorem w942439 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (hM : M.v296260 = 1) {k : ℕ} (D : w904492.v999155 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = w904492.w004295 (N v)) {s : K × K} (hs : s ≠ 0) :
    v754111 hM N D.z s = (D.h hM).v892529 s :=
  w372711 hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def w211627 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem w257241 (K : Type) [Field K] (v : Fin 3) : w904492.w004295 (w447294 K v) = w837720 K (w211627 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [w447294, w904492.w004295, w211627, w837720]
theorem w869711 (v : Fin 3) : (w211627 v).det = 1 := by
  fin_cases v <;> simp [w211627]
theorem w526974 (v : Fin 3) : v232916 (w211627 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [w211627]
theorem w910310 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : v746865} {Γ : Type} {Z : w131897 → Γ} {I : Finset v642603} {l : ℝ≥0} {ρ : ℕ}
theorem w791305 (P : Nat.Primes) (h : Loc Z) : A.w420401 P (w501155 A.tow058570 l Z) = w501155 (A.res P) l Z := by
  rw [w501155, v746865.w817772, v746865.w089514 P (w080701.w437213 h), w501155]
theorem w608123 (P : Nat.Primes) (y : A.M.F) : A.w420401 P (v708981 ρ y) = v708981 ρ (A.w420401 P y) := by
  rw [v708981, v708981, v746865.w757567, v746865.w526263]

theorem w662245 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set v642603)) :
    A.w152852 (v708981 ρ (w501155 A.tow058570 l Z)) ∧
    d.D (v708981 ρ (w501155 A.tow058570 l Z)) ≤ C * (w903466.w225675 (w501155 A.tow058570 l Z) + 1) ∧
    ∀ a, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit ((v708981 ρ (w501155 A.tow058570 l Z)).step a) := by
  have on := w142571.w861120 (w080701.w736670.1 h)
  have w937026 := on.v563462 (ξ := l) (by positivity)
  rw [w501155, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.w780036 _ 1 0 one_pos ρ ⟨I, w937026⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [v708981, w560912.w664324]
  split_ifs
  exacts [v747052.v968609.top _, .gen ⟨_, _, ⟨I, w937026⟩, w937026, rfl⟩, .bot _]

theorem w496570 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) (h : Loc Z) : A.w152852 (v708981 ρ (w501155 A.tow058570 l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [w501155, w903466.v720974]
    exact (v746865.w152852.v665726.v189190 0 one_pos).v311397 ρ
  · exact (w662245 hA hl h.choose_spec).1

theorem w782167 {d : v622112 A} {C : ℝ} (hA : d.w339979 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.w152852 (y v))
    (hρ : ∀ v, w904492.w327685 (y v) ρ) (P : Nat.Primes) : w903466.w225675 (v754111 A.mass (w447294 ℚ) y (0, 1)) ≤
      w903466.w225675 (v568159 (K := AlgebraicClosure (ZMod P)) P (w447294 _) (fun v => A.w420401 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := w662444 (M := A.M) w692289 (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := w662444 (M := (A.res P).M) w692289 (ρ := fun _ => ρ)
    fun v => v746865.w267651 P (hρ v)
  let E : v746865.w494126 A 3 := ⟨D, w211627, fun v => (hg v).trans (w257241 ℚ v), w869711, hf, 1, w526974⟩
  obtain ⟨w336717, h0, -, hP⟩ := hA.goodReduction E
  have w938749 := (hP P D' ⟨fun v => (hg' v).trans (w257241 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (w910310 ℚ) (w910310 _)
  rw [← w942439 _ D' hg' (w910310 _), ← w942439 _ D hg (w910310 ℚ), hz'] at w938749
  rw [w458405 (A.res P).mass P w692289 fun v => ⟨ρ, v746865.w267651 P (hρ v)⟩]
  exact le_of_sq_le_sq (w938749.ge.trans' (by linarith [h0 P])) (w603083 _)

end w357961.w075803
