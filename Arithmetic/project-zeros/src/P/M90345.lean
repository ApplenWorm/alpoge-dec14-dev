module
public import P.M69642
public import P.M45441
public import P.M54562
public import P.M28359
public import P.M03955
import P.M41166
import P.M01621
import P.M51952
import P.M62650
import P.M02258

@[expose] public section

open Filter
namespace w357961.v622112
variable {A : v746865} (d : v622112 A)

theorem w988221 : ∃ C, d.w339979 C := by
  have h : ∀ᶠ C in atTop, d.w339979 C := by
    filter_upwards [eventually_ge_atTop 0, d.w878571, d.w631431, d.w510894,
      d.w280056, d.w638768, d.w493448, d.w835270, d.w935337,
      d.w102617] with C h0 hp hb w111155 hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, w111155, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end w357961.v622112
