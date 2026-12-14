module
public import P.M20256

public section

namespace w387988

open w351061

theorem w162937 : w420987 := by
  intro w864562 w967068 W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (w864562 W p h).1, fun h => (w967068 W p h).1⟩

end w387988
