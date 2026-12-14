import P.M33989
import P.M30747
set_option autoImplicit false

namespace w258468.w416438.W
open w803620 w258468.W Submodule
theorem w263240 (w676138 : w803620.w846000) (w786356 : w803620.w785269) (w972652 : w803620.w771207) (w938558 : w803620.w920300) (ord : w803620.w453838) (w938749 : w803620.w250492) (w266859 : w803620.w823793) (cn : w803620.w171515) (sub : w803620.w456900) (w075181 : w803620.w230998) (w761743 : w803620.w942037)
    (tow : w803620.w111595) : w258468.W.w835588 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * w852492.w488808 n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : w488775 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.v236714 .v570375) (.mul .v952775 (.pow .v952775 .v570375))) (.pow (.v639272 (.mul (.mul .v952775 (.pow .v952775 .v570375)) .v952775)) .v570375)
    have b : w488775 7 20 (n + m) (a n) := by
      rw [ha, w852492.w488808]
      exact .add .v952775 (.mul .v952775 (.mul (.pow .v952775 .v570375) (.mul (.mul .v952775 .v570375) (.mul .v952775 k.mono))))
    exact w488775.mono (j := 30) (.pow (.add (.v639272 (.mul .v952775 b.mono)) (.add (.v639272 (.mul (.mul (.v639272 (.mul .v952775 b.mono)) .v570375) .v570375)) b.mono)) (.v639272 .v570375))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ w770129 g gt cd μ w310890 w b w277002 l r
  obtain ⟨i, i0, ne, -⟩ := (w761743 k K fg σ z D f 0).2.2.2.2.2 gt
  exact w310048 sub w075181 w761743 tow (w279451 w676138 w786356 w972652 w938558 ord w938749 w266859 cn n) (ha n) m0 h (n + 1) k k K σ z D w770129 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ w310890 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ w310890, (w075181 k k K _ i).1 ne⟩
    ⟨w, b, w277002, l, by rwa [v857391, span_eq]⟩
end w258468.w416438.W
