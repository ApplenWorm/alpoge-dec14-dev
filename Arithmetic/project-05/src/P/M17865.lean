import P.M56513
import P.M55037
import P.M32890

namespace w630365

open NumberField

theorem w331879 : w273253 := by
  intro K _ A
  obtain ⟨w395860, lists⟩ := w562623
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, w023062⟩ := w395860.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (w023062 A).2.2.1.toFinset
  have good : A.w085875 A.v931964 δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, w634773⟩ :=
    (((lists _ _).1 w439130.w832602.w300679).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := w634773
  exact ⟨_, ⟨c⟩⟩

end w630365
