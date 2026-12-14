module
public import P.M07184
public import P.M69547

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def w502031 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), w868674 W L f → w682200 (W.baseChange ℚ).LFunction G →
      w401524 f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (w239225 (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / w685127 (K 49)) ^ k * B *
            w707298 (1 / ((m : ℝ) + 1)) (K m) (w445573 W) *
            w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            w663271 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / w685127 (K 49)) ^ (k - 1) * v292456 (W.baseChange ℚ) P

def w705070 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) →
    w390447 (w685127 (K 49) / 2) (w239225 (K 49))

theorem w133287 (w858625 : w848177) (w634877 : w403854)
    (w863199 : w023990) (hInt : w129370) (w126156 : w261845) :
    w502031 := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := w215568 hInt w126156 hK
  obtain ⟨hc, hL⟩ := w634877 _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have w316566 : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact w858625 _ _ _ _ (by positivity) w316566 (w726460 (hK m)) (hK m) hc hL (w863199 _ hS)
    W L M f G r k B hD hG hB P hP

theorem w593557 (w462405 : w696731) (w634877 : w403854)
    (w863199 : w023990) (hInt : w129370) (w126156 : w261845) :
    w705070 := by
  intro K hK
  have hS := w215568 hInt w126156 hK
  obtain ⟨hc, hL⟩ := w634877 _ hS
  exact w462405 _ _ hc hL (w863199 _ hS)

end w387988
