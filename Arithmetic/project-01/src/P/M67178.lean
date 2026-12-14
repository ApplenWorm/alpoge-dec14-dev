import P.M18148
import P.M11245

set_option autoImplicit false

namespace w675311

theorem w940486 : v119115 → w321855 := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := w638817.w382262 (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, w638817.w002935 o.sat o.gen o.w891976 o.w643805 o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end w675311
