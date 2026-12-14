import P.M37230
import P.M11848
import P.M01568
import P.M97386
import P.M82907
import P.M79669
import P.M17388

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

theorem w233665 (w513141 : w321777) (w831082 : w796095) (hB : w568884) (hN : w813041)
    (hL : w239887) (hA : w912372) : w797187 w316249 := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 w639332 a b hb hab w619423
  subst hd
  obtain ⟨R, hR⟩ := w513141 F q r G B a b hq hr hG hsq hB0 w639332 hb hab
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩ := hB F q r G B a b R hq hr hB0 hR w619423
  obtain ⟨n1, w570428, w074350, w809400⟩ := hN F q r G B a b R hq hr hB0 hR w619423
  refine ⟨w351061.ht ((a : F) / b), R.v489398 G, R.w379329, R.w717333, R.w627731, R.v565426 G,
    w370835 (R.v080867 G) / finrank ℚ F, R.w223371 G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ w316249 (finrank ℚ F) q r * (w627752 F + B) := by
    have : (1 : ℝ) ≤ w627752 F := w421693 F
    positivity
  exact {
    rel := w831082 F q r K' G B a b R hR
    w475112 := hR.w475112
    coeff := h1
    w739387 := ⟨R.w139132, R.w586642, R.w418693, rfl, hR.w739387⟩
    ne := ⟨hR.w257744.1, hR.w257744.2.1, hR.w257744.2.2.1, h7, w911673⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, w619423⟩
    point := ⟨w376869, w004267⟩
    norm_a := w754179
    mean := ⟨n1, w570428⟩
    beta := w074350
    core := w809400
    lead := hL F q r K' G B a b R hq hr hB0 hR w619423
    all := hA F q r K' G B a b R hq hr hB0 hR w619423 }

theorem w582175 (w188411 : w340264) (hPL : w841131) (hSC : w834516)
    (hSA : w574053) (w962639 : w151706) (w833363 : w907107) (w840653 : w903215) (hTS : w676265)
    (w514544 : w056333) (w679236 : w964054) (w489504 : w107227) (w737560 : w096725)
    (w462405 : w598411) (hRE : w831775) (w831082 : w796095) (hB : w568884) (hN : w081109)
    (hL : w734298) (hA : w681811) : w797187 w316249 :=
  w233665
    (hRE (w462405 w188411 hPL hSC hSA w833363 w220073) w840653 hSA w962639 hTS w514544 w679236 w489504 (w455887 w533247 w694273 w220073) w096180)
    w831082 hB (hN w737560 w220073) (hL w220073) (hA w737560 w220073)

end w439130.w000119
