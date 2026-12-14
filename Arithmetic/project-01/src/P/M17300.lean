import P.M45289
import P.M02978

set_option autoImplicit false
namespace w675311.E
theorem w481922 : v119115 → w990209 → v876945 → w963990 := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.w382273 f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    w003379.v537254 o.tow566127 o.w043282 o.w356663 hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (w003379.v952775 l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end w675311.E
