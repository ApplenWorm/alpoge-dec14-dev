module
public import P.M43957

@[expose] public section

namespace w439130.w611278

private theorem w245408 {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (w935257 (g := g) hM k) := by
  intro c c' h
  simp only [w935257, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have w245098 : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) w245098
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem w691043 : w702072 := by
  intro g M hM k hk
  have hfin : Finite (w935068 g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (w245408 hM hk)), fun _ => rfl⟩

end w439130.w611278
