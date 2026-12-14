import P.M14806
noncomputable section
namespace w439130.w618655
open MvPolynomial V.w052580 w824234 Encodable w132453

theorem w400707 : w409251 := by
  intro T S C
  obtain ⟨w837581, w818509, w816495⟩ := S.list
  obtain ⟨N, cN, hN⟩ := w674614 C
  obtain ⟨Z, w519884, w512847⟩ := w499136 T
  obtain ⟨A, w929975, hA⟩ := w274037 T
  obtain ⟨U, w441057, hU⟩ := w395527 T
  obtain ⟨w641763, w995075, w495959⟩ := S.prog _ _ N cN
  obtain ⟨w473129, w457126, w808668⟩ := S.prog _ _ Z w519884
  obtain ⟨w234091, w930793, w091380⟩ := S.prog _ _ A w929975
  obtain ⟨w067719, w441373, hGU⟩ := S.prog _ _ U w441057
  have w148793 : w733139 fun b : ℕ => w473129 (w837581 (b + (w837581 (b * b + b) + 2) ^ 2)) := by fun_prop
  have w410407 : w733139 fun b : ℕ => w067719 ((b + w837581 ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have w563421 : w733139 fun b : ℕ => w234091 (w837581 b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List v107705) + w473129 (w837581 (b + (w837581 (b * b + b) + 2) ^ 2)) + w641763 b +
    w234091 (w837581 b) + w067719 ((b + w837581 ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((w733139.const _).add w148793).add w995075).add w563421).add w410407, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => w132453.w027625.mono (w469531 V p) (by omega)
  · exact fun V p b hp => w132453.w027625.mono (w632186 T w816495 w512847 w808668 V p b hp) (by omega)
  · exact fun V R b h => w132453.w027625.mono (w770999 hN w495959 V R b h) (by omega)
  · exact fun V J _ R b w513829 h => w132453.w027625.mono (w495360 hA w091380 w816495 V J R b w513829 h) (by omega)
  · exact fun V W R b h => w132453.w027625.mono (w070775 S hU hGU w816495 V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := w024504 S hU hGU w816495 V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end w439130.w618655
