import P.M25505
import P.M53700

set_option autoImplicit false
namespace w581521.w355979.C

theorem v500975 (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w624511 : w810138.w831177) (w407511 : w810138.w672972) : w447711 := w149447 w293067 w079641 w624511 w407511

theorem w628094 : w394847 := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, w911673⟩ := w680807 ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (w911673 i k).trans_eq (by simp)⟩

end w581521.w355979.C
