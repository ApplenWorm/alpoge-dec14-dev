import P.M17918
import P.M23630

set_option autoImplicit false
noncomputable section
namespace w675311.C
open w419881.w688233 w419881.w351627 w341306.w618655.w935852

theorem w979989 : w202431 → w530796 := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.tow032377
  have s := w931733.v044035 K o.w282105 o.w076596 o.w377076 (w616670 K (w317951 K hs (w220534 1))) hN (w317951 K hn (w220534 1)) hk hT hp hG hy hτ
  refine v694194 s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, w780697, w991243, u4, w801816, x, t, i, v1, v2, v3, w490815⟩ =>
    ⟨a none, fun o => a (some o), f, u1, w780697, w991243 none, fun o => w991243 (some o), u4, fun x t h => (w801816 x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, w490815⟩,
    fun ⟨a₀, a, f, u1, w780697, u0, w991243, u4, w801816, x, t, v, i, w490815⟩ => ⟨fun o => o.elim a₀ a, f, u1, w780697, Option.forall.2 ⟨u0, w991243⟩, u4,
      fun x t h1 h2 h3 => (w801816 x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, w490815⟩⟩)

end w675311.C
