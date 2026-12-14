import P.M70619

set_option autoImplicit false
namespace w581521.w234091
theorem w971210 (k : K) (m0 : v132643) : F.w534748 := fun D C σ y y' u U U' m c => by
  obtain ⟨u', w, -⟩ := (m0 D (w964141 C) σ y y' u m).1
  have a := k D u u' w U U' c
  exact ⟨a.1, fun V c' => by simpa using (a.2.1 U V c').1, a.2.2.1, fun r => (k D u' u w.symm U' U (a.2.2.2.2 r).1).2.2.2.1⟩
end w581521.w234091
